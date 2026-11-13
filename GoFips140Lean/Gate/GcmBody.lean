/-
  Gate/GcmBody.lean — the lowered bodies of the GCM core and of the
  functions it calls outside its package, the lookups of `gcmProg`, its start
  state and the invariant the calls keep; and the block cipher's theorems
  carried from `aesProg` to `gcmProg`.

  As in Gate/AesBody.lean, each function of Phase2/GCMProg.lean is written out
  once as a literal (parameters and body), compared with the translation
  (`#guard`) and proved equal to it by the kernel (`kernel_rfl`), so that
  every later lemma is stated over the literal and never unfolds the
  lowering.

  * The bodies the proofs take apart are split as they consume them:
    `ghash` into the statements before the table (`ghashPre`), the table loop
    (`ghashTableLoop`, a condition loop with its body `ghashTableBody`), the
    loop over the inputs (`ghashRange`) and the two stores of the result
    (`ghashPost`); `ghashMul` into its counted outer loop (`mulOuter`) and the
    body of its inner condition loop (`mulInnerBody`);
    `gcmCounterCryptGeneric` into the three calls of one block (`ctrStep`),
    the loop and the tail.
  * `subtle.XORBytes` is declared (Phase2/XorBytes.lean), so no statement
    here names its definition: `lookup_xorBytes` gives the linked entry as
    the literal directly, checked by the kernel, as Gate/Sha512Hash.lean does
    for `fips140.RecordApproved`.
  * `aesProg` is closed on its seventeen names (`aesProg_closed`), so
    `callWith gcmProg` agrees with `callWith aesProg` on them
    (`gcm_aes_callWith`), and the block cipher's theorem holds in `gcmProg`
    (`encryptBlockInternal_gcmProg`), with the block read at the `cipher`
    field of a `GCM` (`encryptBlockInternal_gcm`) and in place
    (`encryptBlockInternal_inPlace`). `gcmProg` is closed on all its names
    (`gcmProg_closed`).
  * `gcmDepth` is the call fuel each function needs: the depth of the calls
    below it. A call lemma for `f` is stated at `n + depth`; the guards check
    that one unit less stops with `.outOfFuel`.
  * The start state holds the eleven AES tables, `errOpen` in cell 11 and
    `ghashReductionTable` in cell 12 (`gcmStartState_eq`); `GcmOK` says a
    state still does, and is kept by appends and by writes at cells from 13
    on. `Grows` says one heap is another with cells appended.
-/
import GoFips140Lean.Phase2.GCMProg
import GoFips140Lean.Compose.ProgExt
import GoFips140Lean.Compose.RelocAlloc
import GoFips140Lean.Gate.AesCipher
import GoFips140Lean.Go.KernelRfl

namespace Go.Gate.GcmBody

open Go Go.Compose Go.Phase1.AesGcm.Src Go.Gate.AesTables Go.Gate.AesBody Go.Gate.AesDeps
  Go.Gate.AesWords Go.Gate.AesCipher
open Go.Phase2.AES (aesProg byteCell)
open Go.Phase2.GCM (gcmProg gcmFns gcmDeps keyK ivK aadA fullSlice feCell sealSetup hRun)

/-! ## Types and parameters -/

/-- `gcmFieldElement`. -/
def feT : GoType := .strct [("low", .uint64), ("high", .uint64)]

/-- `GCM`: the block (held by value), the two sizes and the empty platform
    data. -/
def gcmT : GoType :=
  .strct [("cipher", blockT), ("nonceSize", .int), ("tagSize", .int), ("gcmPlatformData", .strct [])]

def gcmNewParams : List (String × GoType) :=
  [("cipher", .ptr blockT), ("nonceSize", .int), ("tagSize", .int)]
def newGCMParams : List (String × GoType) :=
  [("g", .ptr gcmT), ("cipher", .ptr blockT), ("nonceSize", .int), ("tagSize", .int)]
def gcmPtrParams : List (String × GoType) := [("g", .ptr gcmT)]
def sealParams : List (String × GoType) :=
  [("out", .slice .byte), ("g", .ptr gcmT), ("nonce", .slice .byte), ("plaintext", .slice .byte),
   ("data", .slice .byte)]
def openParams : List (String × GoType) :=
  [("out", .slice .byte), ("g", .ptr gcmT), ("nonce", .slice .byte), ("ciphertext", .slice .byte),
   ("data", .slice .byte)]
def sealGenericParams : List (String × GoType) :=
  [("out", .slice .byte), ("g", .ptr gcmT), ("nonce", .slice .byte), ("plaintext", .slice .byte),
   ("additionalData", .slice .byte)]
def openGenericParams : List (String × GoType) :=
  [("out", .slice .byte), ("g", .ptr gcmT), ("nonce", .slice .byte), ("ciphertext", .slice .byte),
   ("additionalData", .slice .byte)]
def deriveParams : List (String × GoType) :=
  [("H", .ptr (.array 16 .byte)), ("counter", .ptr (.array 16 .byte)), ("nonce", .slice .byte)]
def ctrParams : List (String × GoType) :=
  [("b", .ptr blockT), ("out", .slice .byte), ("src", .slice .byte),
   ("counter", .ptr (.array 16 .byte))]
def inc32Params : List (String × GoType) := [("counterBlock", .ptr (.array 16 .byte))]
def authParams : List (String × GoType) :=
  [("out", .slice .byte), ("H", .ptr (.array 16 .byte)), ("tagMask", .ptr (.array 16 .byte)),
   ("ciphertext", .slice .byte), ("additionalData", .slice .byte)]
def ghashParams : List (String × GoType) :=
  [("out", .ptr (.array 16 .byte)), ("H", .ptr (.array 16 .byte)), ("inputs", .slice (.slice .byte))]
def reverseBitsParams : List (String × GoType) := [("i", .int)]
def feBinParams : List (String × GoType) := [("x", .ptr feT), ("y", .ptr feT)]
def fePtrParams : List (String × GoType) := [("x", .ptr feT)]
def ghashMulParams : List (String × GoType) := [("productTable", .ptr (.array 16 feT)), ("y", .ptr feT)]
def updateBlocksParams : List (String × GoType) :=
  [("productTable", .ptr (.array 16 feT)), ("y", .ptr feT), ("blocks", .slice .byte)]
def ghashUpdateParams : List (String × GoType) :=
  [("productTable", .ptr (.array 16 feT)), ("y", .ptr feT), ("data", .slice .byte)]
def xorParams : List (String × GoType) := [("dst", .slice .byte), ("x", .slice .byte), ("y", .slice .byte)]
def compareParams : List (String × GoType) := [("x", .slice .byte), ("y", .slice .byte)]
def byteEqParams : List (String × GoType) := [("x", .uint8), ("y", .uint8)]
def bePut64Params : List (String × GoType) := [("b", .slice .byte), ("v", .uint64)]

/-! ## The bodies -/

/-- `gcmNew` (`New` of the gcm package, renamed). -/
def gcmNewBody : List GoStmt :=
  [.define "%t0" (.newObj gcmT),
   .callTo
     (some (.var "%t1"))
     "newGCM"
     [.var "%t0", .var "cipher", .var "nonceSize", .var "tagSize"],
   .ret (.var "%t1")]

/-- `newGCM`. -/
def newGCMBody : List GoStmt :=
  [.ifReturn
     (.bin .or (.bin .lt (.var "tagSize") (.lit 12)) (.bin .gt (.var "tagSize") (.lit 16)))
     (.strctLit [("%r0", .nilPtr), ("%r1", .errNew "cipher: incorrect tag size given to GCM")]),
   .ifReturn
     (.bin .le (.var "nonceSize") (.lit 0))
     (.strctLit [("%r0", .nilPtr), ("%r1", .errNew "cipher: the nonce can't have zero length")]),
   .callTo (some (.var "%t0")) "Block.BlockSize" [.var "cipher"],
   .ifReturn
     (.bin .ne (.var "%t0") (.lit 16))
     (.strctLit [("%r0", .nilPtr), ("%r1", .errNew "cipher: NewGCM requires 128-bit block cipher")]),
   .store (.fld (.deref (.var "g")) "cipher") (.load (.deref (.var "cipher"))),
   .store (.fld (.deref (.var "g")) "nonceSize") (.var "nonceSize"),
   .store (.fld (.deref (.var "g")) "tagSize") (.var "tagSize"),
   .call "initGCM" [.var "g"],
   .ret (.strctLit [("%r0", .var "g"), ("%r1", .errNil)])]

/-- `GCM.NonceSize`. -/
def nonceSizeBody : List GoStmt := [.ret (.load (.fld (.deref (.var "g")) "nonceSize"))]

/-- `GCM.Overhead`. -/
def overheadBody : List GoStmt := [.ret (.load (.fld (.deref (.var "g")) "tagSize"))]

/-- `gcmSeal` (`seal`, renamed). -/
def gcmSealBody : List GoStmt :=
  [.call "sealGeneric" [.var "out", .var "g", .var "nonce", .var "plaintext", .var "data"]]

/-- `gcmOpen` (`open`, renamed). -/
def gcmOpenBody : List GoStmt :=
  [.callTo
     (some (.var "%t0"))
     "openGeneric"
     [.var "out", .var "g", .var "nonce", .var "ciphertext", .var "data"],
   .ret (.var "%t0")]

/-- `sealGeneric`. -/
def sealGenericBody : List GoStmt :=
  [.varDeclHeap "H" (.array 16 .byte),
   .varDeclHeap "counter" (.array 16 .byte),
   .varDeclHeap "tagMask" (.array 16 .byte),
   .call
     "EncryptBlockInternal"
     [.addr (.fld (.deref (.var "g")) "cipher"),
      .slice (.addr (.deref (.var "H"))) (.lit 0) (.lit 16),
      .slice (.addr (.deref (.var "H"))) (.lit 0) (.lit 16)],
   .call
     "deriveCounterGeneric"
     [.addr (.deref (.var "H")), .addr (.deref (.var "counter")), .var "nonce"],
   .call
     "gcmCounterCryptGeneric"
     [.addr (.fld (.deref (.var "g")) "cipher"),
      .slice (.addr (.deref (.var "tagMask"))) (.lit 0) (.lit 16),
      .slice (.addr (.deref (.var "tagMask"))) (.lit 0) (.lit 16),
      .addr (.deref (.var "counter"))],
   .call
     "gcmCounterCryptGeneric"
     [.addr (.fld (.deref (.var "g")) "cipher"),
      .var "out",
      .var "plaintext",
      .addr (.deref (.var "counter"))],
   .varDeclHeap "tag" (.array 16 .byte),
   .call
     "gcmAuthGeneric"
     [.slice (.addr (.deref (.var "tag"))) (.lit 0) (.lit 16),
      .addr (.deref (.var "H")),
      .addr (.deref (.var "tagMask")),
      .slice (.var "out") (.lit 0) (.len (.var "plaintext")),
      .var "additionalData"],
   .copyTo
     none
     (.slice (.var "out") (.len (.var "plaintext")) (.len (.var "out")))
     (.slice (.addr (.deref (.var "tag"))) (.lit 0) (.lit 16))]

/-- `openGeneric`. -/
def openGenericBody : List GoStmt :=
  [.varDeclHeap "H" (.array 16 .byte),
   .varDeclHeap "counter" (.array 16 .byte),
   .varDeclHeap "tagMask" (.array 16 .byte),
   .call
     "EncryptBlockInternal"
     [.addr (.fld (.deref (.var "g")) "cipher"),
      .slice (.addr (.deref (.var "H"))) (.lit 0) (.lit 16),
      .slice (.addr (.deref (.var "H"))) (.lit 0) (.lit 16)],
   .call
     "deriveCounterGeneric"
     [.addr (.deref (.var "H")), .addr (.deref (.var "counter")), .var "nonce"],
   .call
     "gcmCounterCryptGeneric"
     [.addr (.fld (.deref (.var "g")) "cipher"),
      .slice (.addr (.deref (.var "tagMask"))) (.lit 0) (.lit 16),
      .slice (.addr (.deref (.var "tagMask"))) (.lit 0) (.lit 16),
      .addr (.deref (.var "counter"))],
   .define
     "tag"
     (.slice
        (.var "ciphertext")
        (.bin .sub (.len (.var "ciphertext")) (.load (.fld (.deref (.var "g")) "tagSize")))
        (.len (.var "ciphertext"))),
   .assign
     "ciphertext"
     (.slice
        (.var "ciphertext")
        (.lit 0)
        (.bin .sub (.len (.var "ciphertext")) (.load (.fld (.deref (.var "g")) "tagSize")))),
   .varDeclHeap "expectedTag" (.array 16 .byte),
   .call
     "gcmAuthGeneric"
     [.slice (.addr (.deref (.var "expectedTag"))) (.lit 0) (.lit 16),
      .addr (.deref (.var "H")),
      .addr (.deref (.var "tagMask")),
      .var "ciphertext",
      .var "additionalData"],
   .callTo
     (some (.var "%t0"))
     "subtle.ConstantTimeCompare"
     [.slice
        (.addr (.deref (.var "expectedTag")))
        (.lit 0)
        (.load (.fld (.deref (.var "g")) "tagSize")),
      .var "tag"],
   .ifElse
     (.bin .ne (.var "%t0") (.lit 1))
     [.define "%t1" (.global "errOpen"),
      .define "%t2" (.load (.deref (.var "%t1"))),
      .ret (.var "%t2")]
     [],
   .call
     "gcmCounterCryptGeneric"
     [.addr (.fld (.deref (.var "g")) "cipher"),
      .var "out",
      .var "ciphertext",
      .addr (.deref (.var "counter"))],
   .ret .errNil]

/-- `deriveCounterGeneric`. -/
def deriveCounterBody : List GoStmt :=
  [.ifElse
     (.bin .eq (.len (.var "nonce")) (.lit 12))
     [.copyTo none (.slice (.var "counter") (.lit 0) (.lit 16)) (.var "nonce"),
      .store (.idx (.deref (.var "counter")) (.lit 15)) (.conv .byte (.lit 1))]
     [.define "lenBlock" (.makeSlice .byte 16),
      .call
        "byteorder.BEPutUint64"
        [.slice (.var "lenBlock") (.lit 8) (.len (.var "lenBlock")),
         .bin .mul (.conv .uint64 (.len (.var "nonce"))) (.lit 8)],
      .callTo
        none
        "ghash"
        [.var "counter", .var "H", .sliceLit (.slice .byte) [.var "nonce", .var "lenBlock"]]]]

/-- One block of `gcmCounterCryptGeneric`: the mask, the counter step and
    the XOR. The loop's body and the tail both begin with it. -/
def ctrStep : List GoStmt :=
  [.call
     "EncryptBlockInternal"
     [.var "b",
      .slice (.addr (.deref (.var "mask"))) (.lit 0) (.lit 16),
      .slice (.var "counter") (.lit 0) (.lit 16)],
   .call "gcmInc32" [.var "counter"],
   .call
     "subtle.XORBytes"
     [.var "out", .var "src", .slice (.addr (.deref (.var "mask"))) (.lit 0) (.lit 16)]]

/-- The body of `gcmCounterCryptGeneric`'s loop over full blocks. -/
def ctrLoopBody : List GoStmt :=
  ctrStep ++
  [.assign "out" (.slice (.var "out") (.lit 16) (.len (.var "out"))),
   .assign "src" (.slice (.var "src") (.lit 16) (.len (.var "src")))]

/-- `gcmCounterCryptGeneric`. -/
def counterCryptBody : List GoStmt :=
  [.varDeclHeap "mask" (.array 16 .byte),
   .forCond (.bin .ge (.len (.var "src")) (.lit 16)) ctrLoopBody,
   .ifElse (.bin .gt (.len (.var "src")) (.lit 0)) ctrStep []]

/-- `gcmInc32`. -/
def inc32Body : List GoStmt :=
  [.define
     "ctr"
     (.slice (.var "counterBlock") (.bin .sub (.conv .int (.lit 16)) (.lit 4)) (.lit 16)),
   .callTo (some (.var "%t0")) "byteorder.BEUint32" [.var "ctr"],
   .call "byteorder.BEPutUint32" [.var "ctr", .bin .add (.var "%t0") (.lit 1)]]

/-- `gcmAuthGeneric`. -/
def authBody : List GoStmt :=
  [.call "gcmCheckGenericIsExpected" [],
   .define "lenBlock" (.makeSlice .byte 16),
   .call
     "byteorder.BEPutUint64"
     [.slice (.var "lenBlock") (.lit 0) (.lit 8),
      .bin .mul (.conv .uint64 (.len (.var "additionalData"))) (.lit 8)],
   .call
     "byteorder.BEPutUint64"
     [.slice (.var "lenBlock") (.lit 8) (.len (.var "lenBlock")),
      .bin .mul (.conv .uint64 (.len (.var "ciphertext"))) (.lit 8)],
   .varDeclHeap "S" (.array 16 .byte),
   .callTo
     none
     "ghash"
     [.addr (.deref (.var "S")),
      .var "H",
      .sliceLit (.slice .byte) [.var "additionalData", .var "ciphertext", .var "lenBlock"]],
   .call
     "subtle.XORBytes"
     [.var "out",
      .slice (.addr (.deref (.var "S"))) (.lit 0) (.lit 16),
      .slice (.var "tagMask") (.lit 0) (.lit 16)]]

/-- `ghash`, up to the product table's loop: the table, `x := H` and
    `productTable[reverseBits(1)] = x`. -/
def ghashPre : List GoStmt :=
  [.varDeclHeap "productTable" (.array 16 feT),
   .callTo (some (.var "%t0")) "byteorder.BEUint64" [.slice (.var "H") (.lit 0) (.lit 8)],
   .callTo (some (.var "%t1")) "byteorder.BEUint64" [.slice (.var "H") (.lit 8) (.lit 16)],
   .define "x" (.strctLit [("low", .var "%t0"), ("high", .var "%t1")]),
   .callTo (some (.var "%t2")) "reverseBits" [.conv .int (.lit 1)],
   .store (.idx (.deref (.var "productTable")) (.var "%t2")) (.var "x")]

/-- The body of `ghash`'s table loop: a doubling and an addition. -/
def ghashTableBody : List GoStmt :=
  [.callTo (some (.var "%t3")) "reverseBits" [.var "i"],
   .callTo (some (.var "%t4")) "reverseBits" [.bin .div (.var "i") (.lit 2)],
   .callTo
     (some (.var "%t5"))
     "ghashDouble"
     [.addr (.idx (.deref (.var "productTable")) (.var "%t4"))],
   .store (.idx (.deref (.var "productTable")) (.var "%t3")) (.var "%t5"),
   .callTo (some (.var "%t6")) "reverseBits" [.bin .add (.var "i") (.lit 1)],
   .callTo (some (.var "%t7")) "reverseBits" [.var "i"],
   .callTo
     (some (.var "%t8"))
     "ghashAdd"
     [.addr (.idx (.deref (.var "productTable")) (.var "%t7")), .addr (.var "x")],
   .store (.idx (.deref (.var "productTable")) (.var "%t6")) (.var "%t8"),
   .compound .add "i" (.lit 2)]

/-- `for i := 2; i < 16; i += 2 { … }`, a condition loop in a scope. -/
def ghashTableLoop : GoStmt :=
  .ifElse
    (.boolLit true)
    [.define "i" (.conv .int (.lit 2)), .forCond (.bin .lt (.var "i") (.lit 16)) ghashTableBody]
    []

/-- The body of `ghash`'s loop over its inputs. -/
def ghashRangeBody : List GoStmt :=
  [.call "ghashUpdate" [.addr (.deref (.var "productTable")), .addr (.var "y"), .var "input"]]

/-- `var y gcmFieldElement` and the loop over the inputs. -/
def ghashRange : List GoStmt :=
  [.varDecl "y" feT, .forRange "%t9" (some "input") (.var "inputs") ghashRangeBody]

/-- `ghash`'s two stores of `y` into `out`. -/
def ghashPost : List GoStmt :=
  [.call
     "byteorder.BEPutUint64"
     [.slice (.var "out") (.lit 0) (.lit 16), .load (.fld (.var "y") "low")],
   .call
     "byteorder.BEPutUint64"
     [.slice (.var "out") (.lit 8) (.lit 16), .load (.fld (.var "y") "high")]]

/-- `ghash`. -/
def ghashBody : List GoStmt := ghashPre ++ [ghashTableLoop] ++ ghashRange ++ ghashPost

/-- `reverseBits`. -/
def reverseBitsBody : List GoStmt :=
  [.assign
     "i"
     (.bin
        .or
        (.bin .and (.bin .shl (.var "i") (.lit 2)) (.lit 12))
        (.bin .and (.bin .shr (.var "i") (.lit 2)) (.lit 3))),
   .assign
     "i"
     (.bin
        .or
        (.bin .and (.bin .shl (.var "i") (.lit 1)) (.lit 10))
        (.bin .and (.bin .shr (.var "i") (.lit 1)) (.lit 5))),
   .ret (.var "i")]

/-- `ghashAdd`. -/
def ghashAddBody : List GoStmt :=
  [.ret
     (.strctLit
        [("low",
          .bin
            .xor
            (.load (.fld (.deref (.var "x")) "low"))
            (.load (.fld (.deref (.var "y")) "low"))),
         ("high",
          .bin
            .xor
            (.load (.fld (.deref (.var "x")) "high"))
            (.load (.fld (.deref (.var "y")) "high")))])]

/-- `ghashDouble`. -/
def ghashDoubleBody : List GoStmt :=
  [.varDecl "double" feT,
   .define
     "msbSet"
     (.bin .eq (.bin .and (.load (.fld (.deref (.var "x")) "high")) (.lit 1)) (.lit 1)),
   .store
     (.fld (.var "double") "high")
     (.bin .shr (.load (.fld (.deref (.var "x")) "high")) (.lit 1)),
   .store
     (.fld (.var "double") "high")
     (.bin
        .or
        (.load (.fld (.var "double") "high"))
        (.bin .shl (.load (.fld (.deref (.var "x")) "low")) (.lit 63))),
   .store (.fld (.var "double") "low") (.bin .shr (.load (.fld (.deref (.var "x")) "low")) (.lit 1)),
   .ifElse
     (.var "msbSet")
     [.store
        (.fld (.var "double") "low")
        (.bin .xor (.load (.fld (.var "double") "low")) (.lit 16212958658533785600))]
     [],
   .ret (.var "double")]

/-- The body of `ghashMul`'s inner loop: one four-bit step of the Horner
    scheme. -/
def mulInnerBody : List GoStmt :=
  [.define "msw" (.bin .and (.load (.fld (.var "z") "high")) (.lit 15)),
   .store (.fld (.var "z") "high") (.bin .shr (.load (.fld (.var "z") "high")) (.lit 4)),
   .store
     (.fld (.var "z") "high")
     (.bin
        .or
        (.load (.fld (.var "z") "high"))
        (.bin .shl (.load (.fld (.var "z") "low")) (.lit 60))),
   .store (.fld (.var "z") "low") (.bin .shr (.load (.fld (.var "z") "low")) (.lit 4)),
   .define "%t0" (.global "ghashReductionTable"),
   .define "%t1" (.load (.idx (.deref (.var "%t0")) (.var "msw"))),
   .store
     (.fld (.var "z") "low")
     (.bin
        .xor
        (.load (.fld (.var "z") "low"))
        (.bin .shl (.conv .uint64 (.var "%t1")) (.lit 48))),
   .define
     "t"
     (.load (.idx (.deref (.var "productTable")) (.bin .and (.var "word") (.lit 15)))),
   .store
     (.fld (.var "z") "low")
     (.bin .xor (.load (.fld (.var "z") "low")) (.load (.fld (.var "t") "low"))),
   .store
     (.fld (.var "z") "high")
     (.bin .xor (.load (.fld (.var "z") "high")) (.load (.fld (.var "t") "high"))),
   .compound .shr "word" (.lit 4),
   .compound .add "j" (.lit 4)]

/-- `for j := 0; j < 64; j += 4 { … }`, a condition loop in a scope. -/
def mulInner : GoStmt :=
  .ifElse
    (.boolLit true)
    [.define "j" (.conv .int (.lit 0)), .forCond (.bin .lt (.var "j") (.lit 64)) mulInnerBody]
    []

/-- The body of `ghashMul`'s outer loop: the word of `y` for this round,
    then the inner loop. -/
def mulOuterBody : List GoStmt :=
  [.define "word" (.load (.fld (.deref (.var "y")) "high")),
   .ifElse
     (.bin .eq (.var "i") (.lit 1))
     [.assign "word" (.load (.fld (.deref (.var "y")) "low"))]
     [],
   mulInner]

/-- `for i := 0; i < 2; i++ { … }`, a counted loop. -/
def mulOuter : GoStmt := .forCount "i" (.conv .int (.lit 2)) mulOuterBody

/-- `ghashMul`. -/
def ghashMulBody : List GoStmt :=
  [.varDecl "z" feT, mulOuter, .store (.deref (.var "y")) (.var "z")]

/-- The body of `updateBlocks`' loop: XOR one block into `y`, multiply. -/
def updateBody : List GoStmt :=
  [.callTo (some (.var "%t0")) "byteorder.BEUint64" [.var "blocks"],
   .store
     (.fld (.deref (.var "y")) "low")
     (.bin .xor (.load (.fld (.deref (.var "y")) "low")) (.var "%t0")),
   .callTo
     (some (.var "%t1"))
     "byteorder.BEUint64"
     [.slice (.var "blocks") (.lit 8) (.len (.var "blocks"))],
   .store
     (.fld (.deref (.var "y")) "high")
     (.bin .xor (.load (.fld (.deref (.var "y")) "high")) (.var "%t1")),
   .call "ghashMul" [.var "productTable", .var "y"],
   .assign "blocks" (.slice (.var "blocks") (.lit 16) (.len (.var "blocks")))]

/-- `updateBlocks`. -/
def updateBlocksBody : List GoStmt :=
  [.forCond (.bin .gt (.len (.var "blocks")) (.lit 0)) updateBody]

/-- `ghashUpdate`. -/
def ghashUpdateBody : List GoStmt :=
  [.define "fullBlocks" (.bin .shl (.bin .shr (.len (.var "data")) (.lit 4)) (.lit 4)),
   .call
     "updateBlocks"
     [.var "productTable", .var "y", .slice (.var "data") (.lit 0) (.var "fullBlocks")],
   .ifElse
     (.bin .ne (.len (.var "data")) (.var "fullBlocks"))
     [.varDeclHeap "partialBlock" (.array 16 .byte),
      .copyTo
        none
        (.slice (.addr (.deref (.var "partialBlock"))) (.lit 0) (.lit 16))
        (.slice (.var "data") (.var "fullBlocks") (.len (.var "data"))),
      .call
        "updateBlocks"
        [.var "productTable",
         .var "y",
         .slice (.addr (.deref (.var "partialBlock"))) (.lit 0) (.lit 16)]]
     []]

/-- The body of the declared `XORBytes`' byte loop. -/
def xorLoopBody : List GoStmt :=
  [.store
     (.sliceIdx (.var "dst") (.var "i"))
     (.bin .xor (.index (.var "x") (.var "i")) (.index (.var "y") (.var "i")))]

/-- `subtle.XORBytes` (declared). -/
def xorBytesBody : List GoStmt :=
  [.define "n" (.min2 (.len (.var "x")) (.len (.var "y"))),
   .ifReturn (.bin .eq (.var "n") (.lit 0)) (.conv .int (.lit 0)),
   .ifPanic (.bin .gt (.var "n") (.len (.var "dst"))) "subtle.XORBytes: dst too short",
   .forCount "i" (.var "n") xorLoopBody,
   .ret (.var "n")]

/-- The body of `ConstantTimeCompare`'s loop. -/
def compareLoopBody : List GoStmt :=
  [.compound .or "v" (.bin .xor (.index (.var "x") (.var "i")) (.index (.var "y") (.var "i")))]

/-- `subtle.ConstantTimeCompare`. -/
def compareBody : List GoStmt :=
  [.ifReturn (.bin .ne (.len (.var "x")) (.len (.var "y"))) (.conv .int (.lit 0)),
   .varDecl "v" .byte,
   .forCount "i" (.len (.var "x")) compareLoopBody,
   .callTo (some (.var "%t0")) "subtle.ConstantTimeByteEq" [.var "v", .conv .uint8 (.lit 0)],
   .ret (.var "%t0")]

/-- `subtle.ConstantTimeByteEq`. -/
def byteEqBody : List GoStmt :=
  [.ret
     (.conv
        .int
        (.bin .shr (.bin .sub (.conv .uint32 (.bin .xor (.var "x") (.var "y"))) (.lit 1)) (.lit 31)))]

/-- `byteorder.BEUint64`. -/
def beUint64Body : List GoStmt :=
  [.define "%t0" (.index (.var "b") (.lit 7)),
   .ret
     (.bin
        .or
        (.bin
           .or
           (.bin
              .or
              (.bin
                 .or
                 (.bin
                    .or
                    (.bin
                       .or
                       (.bin
                          .or
                          (.conv .uint64 (.index (.var "b") (.lit 7)))
                          (.bin .shl (.conv .uint64 (.index (.var "b") (.lit 6))) (.lit 8)))
                       (.bin .shl (.conv .uint64 (.index (.var "b") (.lit 5))) (.lit 16)))
                    (.bin .shl (.conv .uint64 (.index (.var "b") (.lit 4))) (.lit 24)))
                 (.bin .shl (.conv .uint64 (.index (.var "b") (.lit 3))) (.lit 32)))
              (.bin .shl (.conv .uint64 (.index (.var "b") (.lit 2))) (.lit 40)))
           (.bin .shl (.conv .uint64 (.index (.var "b") (.lit 1))) (.lit 48)))
        (.bin .shl (.conv .uint64 (.index (.var "b") (.lit 0))) (.lit 56)))]

/-- `byteorder.BEPutUint64`. -/
def bePutUint64Body : List GoStmt :=
  [.define "%t0" (.index (.var "b") (.lit 7)),
   .store (.sliceIdx (.var "b") (.lit 0)) (.conv .byte (.bin .shr (.var "v") (.lit 56))),
   .store (.sliceIdx (.var "b") (.lit 1)) (.conv .byte (.bin .shr (.var "v") (.lit 48))),
   .store (.sliceIdx (.var "b") (.lit 2)) (.conv .byte (.bin .shr (.var "v") (.lit 40))),
   .store (.sliceIdx (.var "b") (.lit 3)) (.conv .byte (.bin .shr (.var "v") (.lit 32))),
   .store (.sliceIdx (.var "b") (.lit 4)) (.conv .byte (.bin .shr (.var "v") (.lit 24))),
   .store (.sliceIdx (.var "b") (.lit 5)) (.conv .byte (.bin .shr (.var "v") (.lit 16))),
   .store (.sliceIdx (.var "b") (.lit 6)) (.conv .byte (.bin .shr (.var "v") (.lit 8))),
   .store (.sliceIdx (.var "b") (.lit 7)) (.conv .byte (.var "v"))]

#guard ghashBody.length == 11 && ghashPre.length == 6 && ghashTableBody.length == 9
#guard mulInnerBody.length == 12 && ghashMulBody.length == 3
#guard counterCryptBody.length == 3 && ctrLoopBody.length == 5

-- The lowered loop shapes the proofs are stated over: ghashMul's inner loop
-- and ghash's table loop are condition loops in a scope (`i += 2`, `j += 4`
-- are not `i++`), ghashMul's outer loop is counted, and so is XORBytes' byte
-- loop.
#guard (match ghashMulFn.body with
  | [_, .forCount "i" _ [_, _, .ifElse (.boolLit true) [.define "j" _, .forCond _ _] []], _] => true
  | _ => false)
#guard (match ghashFn.body.drop 6 with
  | .ifElse (.boolLit true) [.define "i" _, .forCond _ _] [] :: _ => true
  | _ => false)
#guard (match Go.Phase2.XorBytes.xorBytesFn.body with
  | [_, _, _, .forCount "i" (.var "n") _, _] => true
  | _ => false)

/-! ## The translation is the literal

  Each claim is checked by evaluation (`#guard`), then proved by the kernel
  (`kernel_rfl`). The declared `XORBytes` is not pinned here: its literal is
  reached through the program's lookup (`lookup_xorBytes`), so that no
  statement names the declared definition. -/

#guard Go.Phase1.AesGcm.Src.gcmNewFn.params == gcmNewParams && Go.Phase1.AesGcm.Src.gcmNewFn.body == gcmNewBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl gcmNewFn_eq :
    Go.Phase1.AesGcm.Src.gcmNewFn = { params := gcmNewParams, body := gcmNewBody }

#guard Go.Phase1.AesGcm.Src.newGCMFn.params == newGCMParams && Go.Phase1.AesGcm.Src.newGCMFn.body == newGCMBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl newGCMFn_eq :
    Go.Phase1.AesGcm.Src.newGCMFn = { params := newGCMParams, body := newGCMBody }

#guard Go.Phase1.AesGcm.Src.gCMNonceSizeFn.params == gcmPtrParams && Go.Phase1.AesGcm.Src.gCMNonceSizeFn.body == nonceSizeBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl gCMNonceSizeFn_eq :
    Go.Phase1.AesGcm.Src.gCMNonceSizeFn = { params := gcmPtrParams, body := nonceSizeBody }

#guard Go.Phase1.AesGcm.Src.gCMOverheadFn.params == gcmPtrParams && Go.Phase1.AesGcm.Src.gCMOverheadFn.body == overheadBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl gCMOverheadFn_eq :
    Go.Phase1.AesGcm.Src.gCMOverheadFn = { params := gcmPtrParams, body := overheadBody }

#guard Go.Phase1.AesGcm.Src.sealFn.params == sealParams && Go.Phase1.AesGcm.Src.sealFn.body == gcmSealBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl sealFn_eq :
    Go.Phase1.AesGcm.Src.sealFn = { params := sealParams, body := gcmSealBody }

#guard Go.Phase1.AesGcm.Src.gcmOpenFn.params == openParams && Go.Phase1.AesGcm.Src.gcmOpenFn.body == gcmOpenBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl gcmOpenFn_eq :
    Go.Phase1.AesGcm.Src.gcmOpenFn = { params := openParams, body := gcmOpenBody }

#guard Go.Phase1.AesGcm.Src.sealGenericFn.params == sealGenericParams && Go.Phase1.AesGcm.Src.sealGenericFn.body == sealGenericBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl sealGenericFn_eq :
    Go.Phase1.AesGcm.Src.sealGenericFn = { params := sealGenericParams, body := sealGenericBody }

#guard Go.Phase1.AesGcm.Src.openGenericFn.params == openGenericParams && Go.Phase1.AesGcm.Src.openGenericFn.body == openGenericBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl openGenericFn_eq :
    Go.Phase1.AesGcm.Src.openGenericFn = { params := openGenericParams, body := openGenericBody }

#guard Go.Phase1.AesGcm.Src.deriveCounterGenericFn.params == deriveParams && Go.Phase1.AesGcm.Src.deriveCounterGenericFn.body == deriveCounterBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl deriveCounterGenericFn_eq :
    Go.Phase1.AesGcm.Src.deriveCounterGenericFn = { params := deriveParams, body := deriveCounterBody }

#guard Go.Phase1.AesGcm.Src.gcmCounterCryptGenericFn.params == ctrParams && Go.Phase1.AesGcm.Src.gcmCounterCryptGenericFn.body == counterCryptBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl gcmCounterCryptGenericFn_eq :
    Go.Phase1.AesGcm.Src.gcmCounterCryptGenericFn = { params := ctrParams, body := counterCryptBody }

#guard Go.Phase1.AesGcm.Src.gcmInc32Fn.params == inc32Params && Go.Phase1.AesGcm.Src.gcmInc32Fn.body == inc32Body
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl gcmInc32Fn_eq :
    Go.Phase1.AesGcm.Src.gcmInc32Fn = { params := inc32Params, body := inc32Body }

#guard Go.Phase1.AesGcm.Src.gcmAuthGenericFn.params == authParams && Go.Phase1.AesGcm.Src.gcmAuthGenericFn.body == authBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl gcmAuthGenericFn_eq :
    Go.Phase1.AesGcm.Src.gcmAuthGenericFn = { params := authParams, body := authBody }

#guard Go.Phase1.AesGcm.Src.checkGenericIsExpectedFn.params == [] && Go.Phase1.AesGcm.Src.checkGenericIsExpectedFn.body == []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl gcmCheckGenericIsExpectedFn_eq :
    Go.Phase1.AesGcm.Src.checkGenericIsExpectedFn = { params := [], body := [] }

#guard Go.Phase1.AesGcm.Src.initGCMFn.params == gcmPtrParams && Go.Phase1.AesGcm.Src.initGCMFn.body == []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl initGCMFn_eq :
    Go.Phase1.AesGcm.Src.initGCMFn = { params := gcmPtrParams, body := [] }

#guard Go.Phase1.AesGcm.Src.ghashFn.params == ghashParams && Go.Phase1.AesGcm.Src.ghashFn.body == ghashBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl ghashFn_eq :
    Go.Phase1.AesGcm.Src.ghashFn = { params := ghashParams, body := ghashBody }

#guard Go.Phase1.AesGcm.Src.reverseBitsFn.params == reverseBitsParams && Go.Phase1.AesGcm.Src.reverseBitsFn.body == reverseBitsBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl reverseBitsFn_eq :
    Go.Phase1.AesGcm.Src.reverseBitsFn = { params := reverseBitsParams, body := reverseBitsBody }

#guard Go.Phase1.AesGcm.Src.ghashAddFn.params == feBinParams && Go.Phase1.AesGcm.Src.ghashAddFn.body == ghashAddBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl ghashAddFn_eq :
    Go.Phase1.AesGcm.Src.ghashAddFn = { params := feBinParams, body := ghashAddBody }

#guard Go.Phase1.AesGcm.Src.ghashDoubleFn.params == fePtrParams && Go.Phase1.AesGcm.Src.ghashDoubleFn.body == ghashDoubleBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl ghashDoubleFn_eq :
    Go.Phase1.AesGcm.Src.ghashDoubleFn = { params := fePtrParams, body := ghashDoubleBody }

#guard Go.Phase1.AesGcm.Src.ghashMulFn.params == ghashMulParams && Go.Phase1.AesGcm.Src.ghashMulFn.body == ghashMulBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl ghashMulFn_eq :
    Go.Phase1.AesGcm.Src.ghashMulFn = { params := ghashMulParams, body := ghashMulBody }

#guard Go.Phase1.AesGcm.Src.updateBlocksFn.params == updateBlocksParams && Go.Phase1.AesGcm.Src.updateBlocksFn.body == updateBlocksBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl updateBlocksFn_eq :
    Go.Phase1.AesGcm.Src.updateBlocksFn = { params := updateBlocksParams, body := updateBlocksBody }

#guard Go.Phase1.AesGcm.Src.ghashUpdateFn.params == ghashUpdateParams && Go.Phase1.AesGcm.Src.ghashUpdateFn.body == ghashUpdateBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl ghashUpdateFn_eq :
    Go.Phase1.AesGcm.Src.ghashUpdateFn = { params := ghashUpdateParams, body := ghashUpdateBody }

#guard Go.Fips140.Subtle.Src.compareFn.params == compareParams && Go.Fips140.Subtle.Src.compareFn.body == compareBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl compareFn_eq :
    Go.Fips140.Subtle.Src.compareFn = { params := compareParams, body := compareBody }

#guard Go.Fips140.Subtle.Src.byteEqFn.params == byteEqParams && Go.Fips140.Subtle.Src.byteEqFn.body == byteEqBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl byteEqFn_eq :
    Go.Fips140.Subtle.Src.byteEqFn = { params := byteEqParams, body := byteEqBody }

#guard Go.Phase1.Byteorder.byteorderBEUint64Fn.params == beGetParams && Go.Phase1.Byteorder.byteorderBEUint64Fn.body == beUint64Body
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl byteorderBEUint64Fn_eq :
    Go.Phase1.Byteorder.byteorderBEUint64Fn = { params := beGetParams, body := beUint64Body }

#guard Go.Phase1.Byteorder.byteorderBEPutUint64Fn.params == bePut64Params && Go.Phase1.Byteorder.byteorderBEPutUint64Fn.body == bePutUint64Body
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl byteorderBEPutUint64Fn_eq :
    Go.Phase1.Byteorder.byteorderBEPutUint64Fn = { params := bePut64Params, body := bePutUint64Body }


/-! ## The program's functions

  `gcmProg.lookup` reaches each entry without unfolding the function it
  holds, so the kernel checks the `_raw` forms by comparing names only. -/

#guard sameFn (gcmProg.lookup "gcmNew") (some Go.Phase1.AesGcm.Src.gcmNewFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_gcmNew_raw :
    gcmProg.lookup "gcmNew" = some Go.Phase1.AesGcm.Src.gcmNewFn

theorem lookup_gcmNew :
    gcmProg.lookup "gcmNew" = some { params := gcmNewParams, body := gcmNewBody } := by
  rw [lookup_gcmNew_raw, gcmNewFn_eq]

#guard sameFn (gcmProg.lookup "newGCM") (some Go.Phase1.AesGcm.Src.newGCMFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_newGCM_raw :
    gcmProg.lookup "newGCM" = some Go.Phase1.AesGcm.Src.newGCMFn

theorem lookup_newGCM :
    gcmProg.lookup "newGCM" = some { params := newGCMParams, body := newGCMBody } := by
  rw [lookup_newGCM_raw, newGCMFn_eq]

#guard sameFn (gcmProg.lookup "GCM.NonceSize") (some Go.Phase1.AesGcm.Src.gCMNonceSizeFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_nonceSize_raw :
    gcmProg.lookup "GCM.NonceSize" = some Go.Phase1.AesGcm.Src.gCMNonceSizeFn

theorem lookup_nonceSize :
    gcmProg.lookup "GCM.NonceSize" = some { params := gcmPtrParams, body := nonceSizeBody } := by
  rw [lookup_nonceSize_raw, gCMNonceSizeFn_eq]

#guard sameFn (gcmProg.lookup "GCM.Overhead") (some Go.Phase1.AesGcm.Src.gCMOverheadFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_overhead_raw :
    gcmProg.lookup "GCM.Overhead" = some Go.Phase1.AesGcm.Src.gCMOverheadFn

theorem lookup_overhead :
    gcmProg.lookup "GCM.Overhead" = some { params := gcmPtrParams, body := overheadBody } := by
  rw [lookup_overhead_raw, gCMOverheadFn_eq]

#guard sameFn (gcmProg.lookup "gcmSeal") (some Go.Phase1.AesGcm.Src.sealFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_gcmSeal_raw :
    gcmProg.lookup "gcmSeal" = some Go.Phase1.AesGcm.Src.sealFn

theorem lookup_gcmSeal :
    gcmProg.lookup "gcmSeal" = some { params := sealParams, body := gcmSealBody } := by
  rw [lookup_gcmSeal_raw, sealFn_eq]

#guard sameFn (gcmProg.lookup "gcmOpen") (some Go.Phase1.AesGcm.Src.gcmOpenFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_gcmOpen_raw :
    gcmProg.lookup "gcmOpen" = some Go.Phase1.AesGcm.Src.gcmOpenFn

theorem lookup_gcmOpen :
    gcmProg.lookup "gcmOpen" = some { params := openParams, body := gcmOpenBody } := by
  rw [lookup_gcmOpen_raw, gcmOpenFn_eq]

#guard sameFn (gcmProg.lookup "sealGeneric") (some Go.Phase1.AesGcm.Src.sealGenericFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_sealGeneric_raw :
    gcmProg.lookup "sealGeneric" = some Go.Phase1.AesGcm.Src.sealGenericFn

theorem lookup_sealGeneric :
    gcmProg.lookup "sealGeneric" = some { params := sealGenericParams, body := sealGenericBody } := by
  rw [lookup_sealGeneric_raw, sealGenericFn_eq]

#guard sameFn (gcmProg.lookup "openGeneric") (some Go.Phase1.AesGcm.Src.openGenericFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_openGeneric_raw :
    gcmProg.lookup "openGeneric" = some Go.Phase1.AesGcm.Src.openGenericFn

theorem lookup_openGeneric :
    gcmProg.lookup "openGeneric" = some { params := openGenericParams, body := openGenericBody } := by
  rw [lookup_openGeneric_raw, openGenericFn_eq]

#guard sameFn (gcmProg.lookup "deriveCounterGeneric") (some Go.Phase1.AesGcm.Src.deriveCounterGenericFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_deriveCounterGeneric_raw :
    gcmProg.lookup "deriveCounterGeneric" = some Go.Phase1.AesGcm.Src.deriveCounterGenericFn

theorem lookup_deriveCounterGeneric :
    gcmProg.lookup "deriveCounterGeneric" = some { params := deriveParams, body := deriveCounterBody } := by
  rw [lookup_deriveCounterGeneric_raw, deriveCounterGenericFn_eq]

#guard sameFn (gcmProg.lookup "gcmCounterCryptGeneric") (some Go.Phase1.AesGcm.Src.gcmCounterCryptGenericFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_gcmCounterCryptGeneric_raw :
    gcmProg.lookup "gcmCounterCryptGeneric" = some Go.Phase1.AesGcm.Src.gcmCounterCryptGenericFn

theorem lookup_gcmCounterCryptGeneric :
    gcmProg.lookup "gcmCounterCryptGeneric" = some { params := ctrParams, body := counterCryptBody } := by
  rw [lookup_gcmCounterCryptGeneric_raw, gcmCounterCryptGenericFn_eq]

#guard sameFn (gcmProg.lookup "gcmInc32") (some Go.Phase1.AesGcm.Src.gcmInc32Fn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_gcmInc32_raw :
    gcmProg.lookup "gcmInc32" = some Go.Phase1.AesGcm.Src.gcmInc32Fn

theorem lookup_gcmInc32 :
    gcmProg.lookup "gcmInc32" = some { params := inc32Params, body := inc32Body } := by
  rw [lookup_gcmInc32_raw, gcmInc32Fn_eq]

#guard sameFn (gcmProg.lookup "gcmAuthGeneric") (some Go.Phase1.AesGcm.Src.gcmAuthGenericFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_gcmAuthGeneric_raw :
    gcmProg.lookup "gcmAuthGeneric" = some Go.Phase1.AesGcm.Src.gcmAuthGenericFn

theorem lookup_gcmAuthGeneric :
    gcmProg.lookup "gcmAuthGeneric" = some { params := authParams, body := authBody } := by
  rw [lookup_gcmAuthGeneric_raw, gcmAuthGenericFn_eq]

#guard sameFn (gcmProg.lookup "gcmCheckGenericIsExpected") (some Go.Phase1.AesGcm.Src.checkGenericIsExpectedFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_gcmCheckGenericIsExpected_raw :
    gcmProg.lookup "gcmCheckGenericIsExpected" = some Go.Phase1.AesGcm.Src.checkGenericIsExpectedFn

theorem lookup_gcmCheckGenericIsExpected :
    gcmProg.lookup "gcmCheckGenericIsExpected" = some { params := [], body := [] } := by
  rw [lookup_gcmCheckGenericIsExpected_raw, gcmCheckGenericIsExpectedFn_eq]

#guard sameFn (gcmProg.lookup "initGCM") (some Go.Phase1.AesGcm.Src.initGCMFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_initGCM_raw :
    gcmProg.lookup "initGCM" = some Go.Phase1.AesGcm.Src.initGCMFn

theorem lookup_initGCM :
    gcmProg.lookup "initGCM" = some { params := gcmPtrParams, body := [] } := by
  rw [lookup_initGCM_raw, initGCMFn_eq]

#guard sameFn (gcmProg.lookup "ghash") (some Go.Phase1.AesGcm.Src.ghashFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_ghash_raw :
    gcmProg.lookup "ghash" = some Go.Phase1.AesGcm.Src.ghashFn

theorem lookup_ghash :
    gcmProg.lookup "ghash" = some { params := ghashParams, body := ghashBody } := by
  rw [lookup_ghash_raw, ghashFn_eq]

#guard sameFn (gcmProg.lookup "reverseBits") (some Go.Phase1.AesGcm.Src.reverseBitsFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_reverseBits_raw :
    gcmProg.lookup "reverseBits" = some Go.Phase1.AesGcm.Src.reverseBitsFn

theorem lookup_reverseBits :
    gcmProg.lookup "reverseBits" = some { params := reverseBitsParams, body := reverseBitsBody } := by
  rw [lookup_reverseBits_raw, reverseBitsFn_eq]

#guard sameFn (gcmProg.lookup "ghashAdd") (some Go.Phase1.AesGcm.Src.ghashAddFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_ghashAdd_raw :
    gcmProg.lookup "ghashAdd" = some Go.Phase1.AesGcm.Src.ghashAddFn

theorem lookup_ghashAdd :
    gcmProg.lookup "ghashAdd" = some { params := feBinParams, body := ghashAddBody } := by
  rw [lookup_ghashAdd_raw, ghashAddFn_eq]

#guard sameFn (gcmProg.lookup "ghashDouble") (some Go.Phase1.AesGcm.Src.ghashDoubleFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_ghashDouble_raw :
    gcmProg.lookup "ghashDouble" = some Go.Phase1.AesGcm.Src.ghashDoubleFn

theorem lookup_ghashDouble :
    gcmProg.lookup "ghashDouble" = some { params := fePtrParams, body := ghashDoubleBody } := by
  rw [lookup_ghashDouble_raw, ghashDoubleFn_eq]

#guard sameFn (gcmProg.lookup "ghashMul") (some Go.Phase1.AesGcm.Src.ghashMulFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_ghashMul_raw :
    gcmProg.lookup "ghashMul" = some Go.Phase1.AesGcm.Src.ghashMulFn

theorem lookup_ghashMul :
    gcmProg.lookup "ghashMul" = some { params := ghashMulParams, body := ghashMulBody } := by
  rw [lookup_ghashMul_raw, ghashMulFn_eq]

#guard sameFn (gcmProg.lookup "updateBlocks") (some Go.Phase1.AesGcm.Src.updateBlocksFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_updateBlocks_raw :
    gcmProg.lookup "updateBlocks" = some Go.Phase1.AesGcm.Src.updateBlocksFn

theorem lookup_updateBlocks :
    gcmProg.lookup "updateBlocks" = some { params := updateBlocksParams, body := updateBlocksBody } := by
  rw [lookup_updateBlocks_raw, updateBlocksFn_eq]

#guard sameFn (gcmProg.lookup "ghashUpdate") (some Go.Phase1.AesGcm.Src.ghashUpdateFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_ghashUpdate_raw :
    gcmProg.lookup "ghashUpdate" = some Go.Phase1.AesGcm.Src.ghashUpdateFn

theorem lookup_ghashUpdate :
    gcmProg.lookup "ghashUpdate" = some { params := ghashUpdateParams, body := ghashUpdateBody } := by
  rw [lookup_ghashUpdate_raw, ghashUpdateFn_eq]

-- `subtle.XORBytes` is declared (Phase2/XorBytes.lean): the kernel unfolds the
-- linked entry to the literal here, and no statement names the declared
-- definition. The theorems that use the entry rest on it through this lookup.
#guard sameFn (gcmProg.lookup "subtle.XORBytes") (some { params := xorParams, body := xorBytesBody })
#guard sameFn (gcmProg.lookup "subtle.XORBytes") (some Go.Phase2.XorBytes.xorBytesFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_xorBytes :
    gcmProg.lookup "subtle.XORBytes" = some { params := xorParams, body := xorBytesBody }

#guard sameFn (gcmProg.lookup "subtle.ConstantTimeCompare") (some Go.Fips140.Subtle.Src.compareFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_compare_raw :
    gcmProg.lookup "subtle.ConstantTimeCompare" = some Go.Fips140.Subtle.Src.compareFn

theorem lookup_compare :
    gcmProg.lookup "subtle.ConstantTimeCompare" = some { params := compareParams, body := compareBody } := by
  rw [lookup_compare_raw, compareFn_eq]

#guard sameFn (gcmProg.lookup "subtle.ConstantTimeByteEq") (some Go.Fips140.Subtle.Src.byteEqFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_byteEq_raw :
    gcmProg.lookup "subtle.ConstantTimeByteEq" = some Go.Fips140.Subtle.Src.byteEqFn

theorem lookup_byteEq :
    gcmProg.lookup "subtle.ConstantTimeByteEq" = some { params := byteEqParams, body := byteEqBody } := by
  rw [lookup_byteEq_raw, byteEqFn_eq]

#guard sameFn (gcmProg.lookup "byteorder.BEUint64") (some Go.Phase1.Byteorder.byteorderBEUint64Fn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_beUint64_raw :
    gcmProg.lookup "byteorder.BEUint64" = some Go.Phase1.Byteorder.byteorderBEUint64Fn

theorem lookup_beUint64 :
    gcmProg.lookup "byteorder.BEUint64" = some { params := beGetParams, body := beUint64Body } := by
  rw [lookup_beUint64_raw, byteorderBEUint64Fn_eq]

#guard sameFn (gcmProg.lookup "byteorder.BEPutUint64") (some Go.Phase1.Byteorder.byteorderBEPutUint64Fn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_bePutUint64_raw :
    gcmProg.lookup "byteorder.BEPutUint64" = some Go.Phase1.Byteorder.byteorderBEPutUint64Fn

theorem lookup_bePutUint64 :
    gcmProg.lookup "byteorder.BEPutUint64" = some { params := bePut64Params, body := bePutUint64Body } := by
  rw [lookup_bePutUint64_raw, byteorderBEPutUint64Fn_eq]


/-! ## Distinct names, and the counted loops -/

#guard (allDistinct (gcmNewParams.map Prod.fst) && addrShadowFree (gcmNewParams.map Prod.fst) gcmNewBody) == true
theorem gcmNew_distinct :
    (allDistinct (gcmNewParams.map Prod.fst) && addrShadowFree (gcmNewParams.map Prod.fst) gcmNewBody) = true := by decide +kernel

#guard (allDistinct (newGCMParams.map Prod.fst) && addrShadowFree (newGCMParams.map Prod.fst) newGCMBody) == true
theorem newGCM_distinct :
    (allDistinct (newGCMParams.map Prod.fst) && addrShadowFree (newGCMParams.map Prod.fst) newGCMBody) = true := by decide +kernel

#guard (allDistinct (gcmPtrParams.map Prod.fst) && addrShadowFree (gcmPtrParams.map Prod.fst) nonceSizeBody) == true
theorem nonceSize_distinct :
    (allDistinct (gcmPtrParams.map Prod.fst) && addrShadowFree (gcmPtrParams.map Prod.fst) nonceSizeBody) = true := by decide +kernel

#guard (allDistinct (gcmPtrParams.map Prod.fst) && addrShadowFree (gcmPtrParams.map Prod.fst) overheadBody) == true
theorem overhead_distinct :
    (allDistinct (gcmPtrParams.map Prod.fst) && addrShadowFree (gcmPtrParams.map Prod.fst) overheadBody) = true := by decide +kernel

#guard (allDistinct (sealParams.map Prod.fst) && addrShadowFree (sealParams.map Prod.fst) gcmSealBody) == true
theorem gcmSeal_distinct :
    (allDistinct (sealParams.map Prod.fst) && addrShadowFree (sealParams.map Prod.fst) gcmSealBody) = true := by decide +kernel

#guard (allDistinct (openParams.map Prod.fst) && addrShadowFree (openParams.map Prod.fst) gcmOpenBody) == true
theorem gcmOpen_distinct :
    (allDistinct (openParams.map Prod.fst) && addrShadowFree (openParams.map Prod.fst) gcmOpenBody) = true := by decide +kernel

#guard (allDistinct (sealGenericParams.map Prod.fst) && addrShadowFree (sealGenericParams.map Prod.fst) sealGenericBody) == true
theorem sealGeneric_distinct :
    (allDistinct (sealGenericParams.map Prod.fst) && addrShadowFree (sealGenericParams.map Prod.fst) sealGenericBody) = true := by decide +kernel

#guard (allDistinct (openGenericParams.map Prod.fst) && addrShadowFree (openGenericParams.map Prod.fst) openGenericBody) == true
theorem openGeneric_distinct :
    (allDistinct (openGenericParams.map Prod.fst) && addrShadowFree (openGenericParams.map Prod.fst) openGenericBody) = true := by decide +kernel

#guard (allDistinct (deriveParams.map Prod.fst) && addrShadowFree (deriveParams.map Prod.fst) deriveCounterBody) == true
theorem deriveCounterGeneric_distinct :
    (allDistinct (deriveParams.map Prod.fst) && addrShadowFree (deriveParams.map Prod.fst) deriveCounterBody) = true := by decide +kernel

#guard (allDistinct (ctrParams.map Prod.fst) && addrShadowFree (ctrParams.map Prod.fst) counterCryptBody) == true
theorem gcmCounterCryptGeneric_distinct :
    (allDistinct (ctrParams.map Prod.fst) && addrShadowFree (ctrParams.map Prod.fst) counterCryptBody) = true := by decide +kernel

#guard (allDistinct (inc32Params.map Prod.fst) && addrShadowFree (inc32Params.map Prod.fst) inc32Body) == true
theorem gcmInc32_distinct :
    (allDistinct (inc32Params.map Prod.fst) && addrShadowFree (inc32Params.map Prod.fst) inc32Body) = true := by decide +kernel

#guard (allDistinct (authParams.map Prod.fst) && addrShadowFree (authParams.map Prod.fst) authBody) == true
theorem gcmAuthGeneric_distinct :
    (allDistinct (authParams.map Prod.fst) && addrShadowFree (authParams.map Prod.fst) authBody) = true := by decide +kernel

#guard (allDistinct (([] : List (String × GoType)).map Prod.fst) && addrShadowFree (([] : List (String × GoType)).map Prod.fst) ([] : List GoStmt)) == true
theorem gcmCheckGenericIsExpected_distinct :
    (allDistinct (([] : List (String × GoType)).map Prod.fst) && addrShadowFree (([] : List (String × GoType)).map Prod.fst) ([] : List GoStmt)) = true := by decide +kernel

#guard (allDistinct (gcmPtrParams.map Prod.fst) && addrShadowFree (gcmPtrParams.map Prod.fst) ([] : List GoStmt)) == true
theorem initGCM_distinct :
    (allDistinct (gcmPtrParams.map Prod.fst) && addrShadowFree (gcmPtrParams.map Prod.fst) ([] : List GoStmt)) = true := by decide +kernel

#guard (allDistinct (ghashParams.map Prod.fst) && addrShadowFree (ghashParams.map Prod.fst) ghashBody) == true
theorem ghash_distinct :
    (allDistinct (ghashParams.map Prod.fst) && addrShadowFree (ghashParams.map Prod.fst) ghashBody) = true := by decide +kernel

#guard (allDistinct (reverseBitsParams.map Prod.fst) && addrShadowFree (reverseBitsParams.map Prod.fst) reverseBitsBody) == true
theorem reverseBits_distinct :
    (allDistinct (reverseBitsParams.map Prod.fst) && addrShadowFree (reverseBitsParams.map Prod.fst) reverseBitsBody) = true := by decide +kernel

#guard (allDistinct (feBinParams.map Prod.fst) && addrShadowFree (feBinParams.map Prod.fst) ghashAddBody) == true
theorem ghashAdd_distinct :
    (allDistinct (feBinParams.map Prod.fst) && addrShadowFree (feBinParams.map Prod.fst) ghashAddBody) = true := by decide +kernel

#guard (allDistinct (fePtrParams.map Prod.fst) && addrShadowFree (fePtrParams.map Prod.fst) ghashDoubleBody) == true
theorem ghashDouble_distinct :
    (allDistinct (fePtrParams.map Prod.fst) && addrShadowFree (fePtrParams.map Prod.fst) ghashDoubleBody) = true := by decide +kernel

#guard (allDistinct (ghashMulParams.map Prod.fst) && addrShadowFree (ghashMulParams.map Prod.fst) ghashMulBody) == true
theorem ghashMul_distinct :
    (allDistinct (ghashMulParams.map Prod.fst) && addrShadowFree (ghashMulParams.map Prod.fst) ghashMulBody) = true := by decide +kernel

#guard (allDistinct (updateBlocksParams.map Prod.fst) && addrShadowFree (updateBlocksParams.map Prod.fst) updateBlocksBody) == true
theorem updateBlocks_distinct :
    (allDistinct (updateBlocksParams.map Prod.fst) && addrShadowFree (updateBlocksParams.map Prod.fst) updateBlocksBody) = true := by decide +kernel

#guard (allDistinct (ghashUpdateParams.map Prod.fst) && addrShadowFree (ghashUpdateParams.map Prod.fst) ghashUpdateBody) == true
theorem ghashUpdate_distinct :
    (allDistinct (ghashUpdateParams.map Prod.fst) && addrShadowFree (ghashUpdateParams.map Prod.fst) ghashUpdateBody) = true := by decide +kernel

#guard (allDistinct (xorParams.map Prod.fst) && addrShadowFree (xorParams.map Prod.fst) xorBytesBody) == true
theorem xorBytes_distinct :
    (allDistinct (xorParams.map Prod.fst) && addrShadowFree (xorParams.map Prod.fst) xorBytesBody) = true := by decide +kernel

#guard (allDistinct (compareParams.map Prod.fst) && addrShadowFree (compareParams.map Prod.fst) compareBody) == true
theorem compare_distinct :
    (allDistinct (compareParams.map Prod.fst) && addrShadowFree (compareParams.map Prod.fst) compareBody) = true := by decide +kernel

#guard (allDistinct (byteEqParams.map Prod.fst) && addrShadowFree (byteEqParams.map Prod.fst) byteEqBody) == true
theorem byteEq_distinct :
    (allDistinct (byteEqParams.map Prod.fst) && addrShadowFree (byteEqParams.map Prod.fst) byteEqBody) = true := by decide +kernel

#guard (allDistinct (beGetParams.map Prod.fst) && addrShadowFree (beGetParams.map Prod.fst) beUint64Body) == true
theorem beUint64_distinct :
    (allDistinct (beGetParams.map Prod.fst) && addrShadowFree (beGetParams.map Prod.fst) beUint64Body) = true := by decide +kernel

#guard (allDistinct (bePut64Params.map Prod.fst) && addrShadowFree (bePut64Params.map Prod.fst) bePutUint64Body) == true
theorem bePutUint64_distinct :
    (allDistinct (bePut64Params.map Prod.fst) && addrShadowFree (bePut64Params.map Prod.fst) bePutUint64Body) = true := by decide +kernel

#guard loopBoundSafe "i" (.conv .int (.lit 2)) mulOuterBody == true
theorem mulOuter_safe :
    loopBoundSafe "i" (.conv .int (.lit 2)) mulOuterBody = true := by decide +kernel

#guard loopBoundSafe "i" (.var "n") xorLoopBody == true
theorem xorLoop_safe :
    loopBoundSafe "i" (.var "n") xorLoopBody = true := by decide +kernel

#guard loopBoundSafe "i" (.len (.var "x")) compareLoopBody == true
theorem compareLoop_safe :
    loopBoundSafe "i" (.len (.var "x")) compareLoopBody = true := by decide +kernel

/-! ## The block cipher's names are closed

  `aesProg`'s seventeen functions call only one another, so a program that
  extends `aesProg` runs them as `aesProg` does (Compose/ProgExt.lean). -/

/-- The names of `aesProg`. -/
def aesNames : List String := aesProg.map Prod.fst

#guard aesNames ==
  [ "New", "newOutlined", "newBlock", "newBlockExpanded", "expandKeyGeneric", "subw", "rotw",
    "blockExpanded.roundKeysSize", "encryptBlock", "decryptBlock", "encryptBlockGeneric",
    "decryptBlockGeneric", "checkGenericIsExpected", "EncryptBlockInternal", "Block.BlockSize",
    "byteorder.BEUint32", "byteorder.BEPutUint32" ]
set_option maxRecDepth 100000 in
kernel_rfl aesNames_eq :
    aesNames =
      [ "New", "newOutlined", "newBlock", "newBlockExpanded", "expandKeyGeneric", "subw", "rotw",
        "blockExpanded.roundKeysSize", "encryptBlock", "decryptBlock", "encryptBlockGeneric",
        "decryptBlockGeneric", "checkGenericIsExpected", "EncryptBlockInternal", "Block.BlockSize",
        "byteorder.BEUint32", "byteorder.BEPutUint32" ]

#guard (calleesList newBody).all aesNames.contains
theorem c_new : (calleesList newBody).all aesNames.contains = true := by decide +kernel
#guard (calleesList newOutlinedBody).all aesNames.contains
theorem c_newOutlined : (calleesList newOutlinedBody).all aesNames.contains = true := by decide +kernel
#guard (calleesList newBlockBody).all aesNames.contains
theorem c_newBlock : (calleesList newBlockBody).all aesNames.contains = true := by decide +kernel
#guard (calleesList newBlockExpandedBody).all aesNames.contains
theorem c_newBlockExpanded :
    (calleesList newBlockExpandedBody).all aesNames.contains = true := by decide +kernel
#guard (calleesList expandBody).all aesNames.contains
theorem c_expand : (calleesList expandBody).all aesNames.contains = true := by decide +kernel
#guard (calleesList subwBody).all aesNames.contains
theorem c_subw : (calleesList subwBody).all aesNames.contains = true := by decide +kernel
#guard (calleesList rotwBody).all aesNames.contains
theorem c_rotw : (calleesList rotwBody).all aesNames.contains = true := by decide +kernel
#guard (calleesList rksBody).all aesNames.contains
theorem c_rks : (calleesList rksBody).all aesNames.contains = true := by decide +kernel
#guard (calleesList encryptBlockBody).all aesNames.contains
theorem c_encryptBlock : (calleesList encryptBlockBody).all aesNames.contains = true := by decide +kernel
#guard (calleesList decryptBlockBody).all aesNames.contains
theorem c_decryptBlock : (calleesList decryptBlockBody).all aesNames.contains = true := by decide +kernel
#guard (calleesList encBody).all aesNames.contains
theorem c_enc : (calleesList encBody).all aesNames.contains = true := by decide +kernel
#guard (calleesList decBody).all aesNames.contains
theorem c_dec : (calleesList decBody).all aesNames.contains = true := by decide +kernel
#guard (calleesList ([] : List GoStmt)).all aesNames.contains
theorem c_check : (calleesList ([] : List GoStmt)).all aesNames.contains = true := by decide +kernel
#guard (calleesList internalBody).all aesNames.contains
theorem c_internal : (calleesList internalBody).all aesNames.contains = true := by decide +kernel
#guard (calleesList blockSizeBody).all aesNames.contains
theorem c_blockSize : (calleesList blockSizeBody).all aesNames.contains = true := by decide +kernel
#guard (calleesList beUint32Body).all aesNames.contains
theorem c_beUint32 : (calleesList beUint32Body).all aesNames.contains = true := by decide +kernel
#guard (calleesList bePutUint32Body).all aesNames.contains
theorem c_bePutUint32 : (calleesList bePutUint32Body).all aesNames.contains = true := by decide +kernel

/-- `aesProg` is closed on its names. -/
theorem aesProg_closed : ProgClosed aesProg aesNames := by
  intro f hf
  rw [aesNames_eq] at hf
  simp only [List.contains_eq_any_beq, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl
  · exact ⟨_, lookup_new, c_new⟩
  · exact ⟨_, lookup_newOutlined, c_newOutlined⟩
  · exact ⟨_, lookup_newBlock, c_newBlock⟩
  · exact ⟨_, lookup_newBlockExpanded, c_newBlockExpanded⟩
  · exact ⟨_, lookup_expandKeyGeneric, c_expand⟩
  · exact ⟨_, lookup_subw, c_subw⟩
  · exact ⟨_, lookup_rotw, c_rotw⟩
  · exact ⟨_, lookup_roundKeysSize, c_rks⟩
  · exact ⟨_, lookup_encryptBlock, c_encryptBlock⟩
  · exact ⟨_, lookup_decryptBlock, c_decryptBlock⟩
  · exact ⟨_, lookup_encryptBlockGeneric, c_enc⟩
  · exact ⟨_, lookup_decryptBlockGeneric, c_dec⟩
  · exact ⟨_, lookup_checkGenericIsExpected, c_check⟩
  · exact ⟨_, lookup_encryptBlockInternal, c_internal⟩
  · exact ⟨_, lookup_blockSize, c_blockSize⟩
  · exact ⟨_, lookup_beUint32, c_beUint32⟩
  · exact ⟨_, lookup_bePutUint32, c_bePutUint32⟩

/-- `gcmProg` finds every AES name where `aesProg` does: `aesProg` comes
    first. -/
theorem gcm_lookup_aes (f : String) (hf : aesNames.contains f = true) :
    gcmProg.lookup f = aesProg.lookup f := by
  rw [Go.Phase2.GCM.gcmProg, List.append_assoc]
  exact aesProg_closed.lookup_append _ f hf

/-- `gcmProg` calls an AES function as `aesProg` does, at every call fuel. -/
theorem gcm_aes_callWith (n : Nat) (f : String) (hf : aesNames.contains f = true) :
    callWith gcmProg n f = callWith aesProg n f :=
  callWith_ext aesProg_closed gcm_lookup_aes n f hf

/-! ## The whole program is closed -/

/-- The names `gcmProg` adds to `aesProg`'s. -/
def gcmOwnNames : List String :=
  [ "gcmNew", "newGCM", "GCM.NonceSize", "GCM.Overhead", "gcmSeal", "gcmOpen", "sealGeneric",
    "openGeneric", "deriveCounterGeneric", "gcmCounterCryptGeneric", "gcmInc32", "gcmAuthGeneric",
    "gcmCheckGenericIsExpected", "initGCM", "ghash", "reverseBits", "ghashAdd", "ghashDouble",
    "ghashMul", "updateBlocks", "ghashUpdate", "subtle.XORBytes", "subtle.ConstantTimeCompare",
    "subtle.ConstantTimeByteEq", "byteorder.BEUint64", "byteorder.BEPutUint64" ]

#guard gcmProg.map Prod.fst == aesNames ++ gcmOwnNames
set_option maxRecDepth 100000 in
kernel_rfl gcmProg_names : gcmProg.map Prod.fst = aesNames ++ gcmOwnNames

/-- A body that calls only names of `A` calls only names of `A ++ B`. -/
theorem all_contains_append {l A : List String} (B : List String) (h : l.all A.contains = true) :
    l.all (A ++ B).contains = true := by
  simp only [List.all_eq_true, List.contains_append, Bool.or_eq_true] at h ⊢
  exact fun x hx => Or.inl (h x hx)

#guard (calleesList gcmNewBody).all (aesNames ++ gcmOwnNames).contains
theorem c_gcmNew : (calleesList gcmNewBody).all (aesNames ++ gcmOwnNames).contains = true := by
  decide +kernel
#guard (calleesList newGCMBody).all (aesNames ++ gcmOwnNames).contains
theorem c_newGCM : (calleesList newGCMBody).all (aesNames ++ gcmOwnNames).contains = true := by
  decide +kernel
#guard (calleesList nonceSizeBody).all (aesNames ++ gcmOwnNames).contains
theorem c_nonceSize :
    (calleesList nonceSizeBody).all (aesNames ++ gcmOwnNames).contains = true := by decide +kernel
#guard (calleesList overheadBody).all (aesNames ++ gcmOwnNames).contains
theorem c_overhead :
    (calleesList overheadBody).all (aesNames ++ gcmOwnNames).contains = true := by decide +kernel
#guard (calleesList gcmSealBody).all (aesNames ++ gcmOwnNames).contains
theorem c_gcmSeal : (calleesList gcmSealBody).all (aesNames ++ gcmOwnNames).contains = true := by
  decide +kernel
#guard (calleesList gcmOpenBody).all (aesNames ++ gcmOwnNames).contains
theorem c_gcmOpen : (calleesList gcmOpenBody).all (aesNames ++ gcmOwnNames).contains = true := by
  decide +kernel
#guard (calleesList sealGenericBody).all (aesNames ++ gcmOwnNames).contains
theorem c_sealGeneric :
    (calleesList sealGenericBody).all (aesNames ++ gcmOwnNames).contains = true := by decide +kernel
#guard (calleesList openGenericBody).all (aesNames ++ gcmOwnNames).contains
theorem c_openGeneric :
    (calleesList openGenericBody).all (aesNames ++ gcmOwnNames).contains = true := by decide +kernel
#guard (calleesList deriveCounterBody).all (aesNames ++ gcmOwnNames).contains
theorem c_deriveCounter :
    (calleesList deriveCounterBody).all (aesNames ++ gcmOwnNames).contains = true := by
  decide +kernel
#guard (calleesList counterCryptBody).all (aesNames ++ gcmOwnNames).contains
theorem c_counterCrypt :
    (calleesList counterCryptBody).all (aesNames ++ gcmOwnNames).contains = true := by
  decide +kernel
#guard (calleesList inc32Body).all (aesNames ++ gcmOwnNames).contains
theorem c_inc32 : (calleesList inc32Body).all (aesNames ++ gcmOwnNames).contains = true := by
  decide +kernel
#guard (calleesList authBody).all (aesNames ++ gcmOwnNames).contains
theorem c_auth : (calleesList authBody).all (aesNames ++ gcmOwnNames).contains = true := by
  decide +kernel
#guard (calleesList ([] : List GoStmt)).all (aesNames ++ gcmOwnNames).contains
theorem c_empty :
    (calleesList ([] : List GoStmt)).all (aesNames ++ gcmOwnNames).contains = true := by
  decide +kernel
#guard (calleesList ghashBody).all (aesNames ++ gcmOwnNames).contains
theorem c_ghash : (calleesList ghashBody).all (aesNames ++ gcmOwnNames).contains = true := by
  decide +kernel
#guard (calleesList reverseBitsBody).all (aesNames ++ gcmOwnNames).contains
theorem c_reverseBits :
    (calleesList reverseBitsBody).all (aesNames ++ gcmOwnNames).contains = true := by decide +kernel
#guard (calleesList ghashAddBody).all (aesNames ++ gcmOwnNames).contains
theorem c_ghashAdd :
    (calleesList ghashAddBody).all (aesNames ++ gcmOwnNames).contains = true := by decide +kernel
#guard (calleesList ghashDoubleBody).all (aesNames ++ gcmOwnNames).contains
theorem c_ghashDouble :
    (calleesList ghashDoubleBody).all (aesNames ++ gcmOwnNames).contains = true := by decide +kernel
#guard (calleesList ghashMulBody).all (aesNames ++ gcmOwnNames).contains
theorem c_ghashMul :
    (calleesList ghashMulBody).all (aesNames ++ gcmOwnNames).contains = true := by decide +kernel
#guard (calleesList updateBlocksBody).all (aesNames ++ gcmOwnNames).contains
theorem c_updateBlocks :
    (calleesList updateBlocksBody).all (aesNames ++ gcmOwnNames).contains = true := by
  decide +kernel
#guard (calleesList ghashUpdateBody).all (aesNames ++ gcmOwnNames).contains
theorem c_ghashUpdate :
    (calleesList ghashUpdateBody).all (aesNames ++ gcmOwnNames).contains = true := by
  decide +kernel
#guard (calleesList xorBytesBody).all (aesNames ++ gcmOwnNames).contains
theorem c_xorBytes :
    (calleesList xorBytesBody).all (aesNames ++ gcmOwnNames).contains = true := by decide +kernel
#guard (calleesList compareBody).all (aesNames ++ gcmOwnNames).contains
theorem c_compare :
    (calleesList compareBody).all (aesNames ++ gcmOwnNames).contains = true := by decide +kernel
#guard (calleesList byteEqBody).all (aesNames ++ gcmOwnNames).contains
theorem c_byteEq :
    (calleesList byteEqBody).all (aesNames ++ gcmOwnNames).contains = true := by decide +kernel
#guard (calleesList beUint64Body).all (aesNames ++ gcmOwnNames).contains
theorem c_beUint64 :
    (calleesList beUint64Body).all (aesNames ++ gcmOwnNames).contains = true := by decide +kernel
#guard (calleesList bePutUint64Body).all (aesNames ++ gcmOwnNames).contains
theorem c_bePutUint64 :
    (calleesList bePutUint64Body).all (aesNames ++ gcmOwnNames).contains = true := by
  decide +kernel

#guard progClosed gcmProg (gcmProg.map Prod.fst)
/-- Every function of `gcmProg` calls only functions of `gcmProg`. -/
theorem gcmProg_closed : ProgClosed gcmProg (gcmProg.map Prod.fst) := by
  rw [gcmProg_names]
  intro f hf
  rw [List.contains_append, Bool.or_eq_true] at hf
  rcases hf with hf | hf
  · obtain ⟨fn, hfn, hb⟩ := aesProg_closed f hf
    exact ⟨fn, (gcm_lookup_aes f hf).trans hfn, all_contains_append _ hb⟩
  · simp only [gcmOwnNames, List.contains_eq_any_beq, List.any_cons, List.any_nil,
      Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, lookup_gcmNew, c_gcmNew⟩
    · exact ⟨_, lookup_newGCM, c_newGCM⟩
    · exact ⟨_, lookup_nonceSize, c_nonceSize⟩
    · exact ⟨_, lookup_overhead, c_overhead⟩
    · exact ⟨_, lookup_gcmSeal, c_gcmSeal⟩
    · exact ⟨_, lookup_gcmOpen, c_gcmOpen⟩
    · exact ⟨_, lookup_sealGeneric, c_sealGeneric⟩
    · exact ⟨_, lookup_openGeneric, c_openGeneric⟩
    · exact ⟨_, lookup_deriveCounterGeneric, c_deriveCounter⟩
    · exact ⟨_, lookup_gcmCounterCryptGeneric, c_counterCrypt⟩
    · exact ⟨_, lookup_gcmInc32, c_inc32⟩
    · exact ⟨_, lookup_gcmAuthGeneric, c_auth⟩
    · exact ⟨_, lookup_gcmCheckGenericIsExpected, c_empty⟩
    · exact ⟨_, lookup_initGCM, c_empty⟩
    · exact ⟨_, lookup_ghash, c_ghash⟩
    · exact ⟨_, lookup_reverseBits, c_reverseBits⟩
    · exact ⟨_, lookup_ghashAdd, c_ghashAdd⟩
    · exact ⟨_, lookup_ghashDouble, c_ghashDouble⟩
    · exact ⟨_, lookup_ghashMul, c_ghashMul⟩
    · exact ⟨_, lookup_updateBlocks, c_updateBlocks⟩
    · exact ⟨_, lookup_ghashUpdate, c_ghashUpdate⟩
    · exact ⟨_, lookup_xorBytes, c_xorBytes⟩
    · exact ⟨_, lookup_compare, c_compare⟩
    · exact ⟨_, lookup_byteEq, c_byteEq⟩
    · exact ⟨_, lookup_beUint64, c_beUint64⟩
    · exact ⟨_, lookup_bePutUint64, c_bePutUint64⟩

/-! ## The block cipher in the GCM program -/

/-- The `GCM` struct as the heap holds it: the block by value, the two sizes,
    and the empty platform data. -/
def gcmVal (blk : GoValue) (ns ts : Nat) : GoValue :=
  .strct [("cipher", blk), ("nonceSize", .i64 (Int64.ofNat ns)), ("tagSize", .i64 (Int64.ofNat ts)),
    ("gcmPlatformData", .strct [])]

-- `New(keyK)` puts the key in cell 13 and the block in cell 14, `gcmNew` the
-- `GCM` in cell 15 and returns a pointer to it; the `GCM` holds a copy of the
-- block, the one `aesNew keyK` builds (in its own heap, at cell 12).
#guard (do
  let (r, st) ← Go.Phase2.GCM.gcmNew keyK 12 16
  let (r2, st2) ← Go.Phase2.AES.aesNew keyK
  match r, r2 with
  | .gcm g, .block (.hptr cb []) =>
      let blk ← nth? st2.heap cb
      return (g == .hptr 15 [] && cb == 12 && st.heap.length == 16 &&
        nth? st.heap 13 == some (byteCell keyK) && nth? st.heap 14 == some blk &&
        nth? st.heap 15 == some (gcmVal blk 12 16))
  | _, _ => none) == some true

#guard aesNames.contains "EncryptBlockInternal"
theorem eBI_name : aesNames.contains "EncryptBlockInternal" = true := by decide +kernel

/-- `encryptBlockInternal_cipher` in `gcmProg`. -/
theorem encryptBlockInternal_gcmProg (m : Nat) (st : State) (cb : Nat) (q : List Step) (Nr : Nat)
    (w : List Spec.AES.Word) (pad dec : List UInt32) (cs : Nat) (qs : List Step)
    (offs lens caps : Nat) (bs : List UInt8) (cd : Nat) (qd : List Step) (offd lend capd : Nat)
    (ds : List UInt8) (hT : TablesOK st.heap st.globals) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14)
    (hw : w.length = 4 * (Nr + 1)) (hks : (w.map packW ++ pad).length = 60)
    (hb : readPath (.arr st.heap) (.idx cb :: q) = some (blockOf (bxValue Nr (w.map packW ++ pad) dec)))
    (hsrc : readRange st cs qs offs lens = some (bs.map .u8)) (hls : 16 ≤ lens) (hcs : 16 ≤ caps)
    (hdst : readPath (.arr st.heap) (.idx cd :: qd) = some (.arr (ds.map .u8)))
    (hld : 16 ≤ lend) (hcd : 16 ≤ capd) (hod : offd + lend ≤ ds.length) :
    ∃ heap', modP (.arr st.heap) (.idx cd :: qd)
        (fun _ => some (.arr ((ds.take offd ++ Spec.AES.cipher Nr w bs ++ ds.drop (offd + 16)).map
          .u8))) = some (.arr heap') ∧
      invoke gcmProg (callWith gcmProg (m + 3)) "EncryptBlockInternal"
          [.hptr cb q, .hslice cd qd offd lend capd, .hslice cs qs offs lens caps] st
        = .ok (none, { st with heap := heap' }) := by
  rw [invoke_ext aesProg_closed gcm_lookup_aes _ _ eBI_name]
  exact encryptBlockInternal_cipher m st cb q Nr w pad dec cs qs offs lens caps bs cd qd offd lend
    capd ds hT hNr hNr' hw hks hb hsrc hls hcs hdst hld hcd hod

/-- The block at the `cipher` field of a `GCM`. -/
theorem readPath_cipher {hp : List GoValue} {gc : Nat} {gp : List Step} {blk : GoValue}
    {ns ts : Nat} (hg : readPath (.arr hp) (.idx gc :: gp) = some (gcmVal blk ns ts)) :
    readPath (.arr hp) (.idx gc :: (gp ++ [.fld "cipher"])) = some blk := by
  rw [← List.cons_append, readPath_append, hg]
  simp [gcmVal, readPath]

/-- `EncryptBlockInternal(&g.cipher, dst, src)`, the `GCM` at `(gc, gp)`. -/
theorem encryptBlockInternal_gcm (m : Nat) (st : State) (gc : Nat) (gp : List Step) (ns ts : Nat)
    (Nr : Nat) (w : List Spec.AES.Word) (pad dec : List UInt32) (cs : Nat) (qs : List Step)
    (offs lens caps : Nat) (bs : List UInt8) (cd : Nat) (qd : List Step) (offd lend capd : Nat)
    (ds : List UInt8) (hT : TablesOK st.heap st.globals) (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14)
    (hw : w.length = 4 * (Nr + 1)) (hks : (w.map packW ++ pad).length = 60)
    (hg : readPath (.arr st.heap) (.idx gc :: gp)
      = some (gcmVal (blockOf (bxValue Nr (w.map packW ++ pad) dec)) ns ts))
    (hsrc : readRange st cs qs offs lens = some (bs.map .u8)) (hls : 16 ≤ lens) (hcs : 16 ≤ caps)
    (hdst : readPath (.arr st.heap) (.idx cd :: qd) = some (.arr (ds.map .u8)))
    (hld : 16 ≤ lend) (hcd : 16 ≤ capd) (hod : offd + lend ≤ ds.length) :
    ∃ heap', modP (.arr st.heap) (.idx cd :: qd)
        (fun _ => some (.arr ((ds.take offd ++ Spec.AES.cipher Nr w bs ++ ds.drop (offd + 16)).map
          .u8))) = some (.arr heap') ∧
      invoke gcmProg (callWith gcmProg (m + 3)) "EncryptBlockInternal"
          [.hptr gc (gp ++ [.fld "cipher"]), .hslice cd qd offd lend capd,
           .hslice cs qs offs lens caps] st
        = .ok (none, { st with heap := heap' }) := by
  have hb := readPath_cipher hg
  have h := encryptBlockInternal_gcmProg m st gc (gp ++ [.fld "cipher"]) Nr w pad dec cs qs offs lens
    caps bs cd qd offd lend capd ds hT hNr hNr' hw hks hb hsrc hls hcs hdst hld hcd hod
  exact h

/-- The cipher reads the first sixteen bytes of its input only. -/
theorem ofBytes_take (b : List UInt8) : Spec.AES.St.ofBytes (b.take 16) = Spec.AES.St.ofBytes b := by
  simp [Spec.AES.St.ofBytes, List.getD_eq_getElem?_getD]

theorem cipher_take (Nr : Nat) (w : List Spec.AES.Word) (b : List UInt8) :
    Spec.AES.cipher Nr w (b.take 16) = Spec.AES.cipher Nr w b := by
  simp only [Spec.AES.cipher, ofBytes_take]

/-- `EncryptBlockInternal(&g.cipher, b, b)`, in place: the sixteen bytes of
    `b` replaced by their cipher. -/
theorem encryptBlockInternal_inPlace (m : Nat) (st : State) (gc : Nat) (gp : List Step)
    (ns ts : Nat) (Nr : Nat) (w : List Spec.AES.Word) (pad dec : List UInt32) (cd : Nat)
    (qd : List Step) (offd lend capd : Nat) (ds : List UInt8) (hT : TablesOK st.heap st.globals)
    (hNr : 2 ≤ Nr) (hNr' : Nr ≤ 14) (hw : w.length = 4 * (Nr + 1))
    (hks : (w.map packW ++ pad).length = 60)
    (hg : readPath (.arr st.heap) (.idx gc :: gp)
      = some (gcmVal (blockOf (bxValue Nr (w.map packW ++ pad) dec)) ns ts))
    (hdst : readPath (.arr st.heap) (.idx cd :: qd) = some (.arr (ds.map .u8)))
    (hld : 16 ≤ lend) (hcd : 16 ≤ capd) (hod : offd + lend ≤ ds.length) :
    ∃ heap', modP (.arr st.heap) (.idx cd :: qd)
        (fun _ => some (.arr ((ds.take offd ++ Spec.AES.cipher Nr w ((ds.drop offd).take 16) ++
          ds.drop (offd + 16)).map .u8))) = some (.arr heap') ∧
      invoke gcmProg (callWith gcmProg (m + 3)) "EncryptBlockInternal"
          [.hptr gc (gp ++ [.fld "cipher"]), .hslice cd qd offd lend capd,
           .hslice cd qd offd lend capd] st
        = .ok (none, { st with heap := heap' }) := by
  have hsrc : readRange st cd qd offd lend = some (((ds.drop offd).take lend).map .u8) := by
    simp [readRange, readLoc_heap_eq, hdst, hod]
  have hc : Spec.AES.cipher Nr w ((ds.drop offd).take lend)
      = Spec.AES.cipher Nr w ((ds.drop offd).take 16) := by
    rw [← cipher_take Nr w ((ds.drop offd).take lend), List.take_take, Nat.min_eq_left hld]
  rw [← hc]
  exact encryptBlockInternal_gcm m st gc gp ns ts Nr w pad dec cd qd offd lend capd _ cd qd offd lend
    capd ds hT hNr hNr' hw hks hg hsrc hld hcd hdst hld hcd hod

-- The in-place call on test case 4's key and sixteen zero bytes (`hRun`, the
-- first call of `sealGeneric`) gives the cipher of the zero block: test
-- case 4's `H`.
#guard (do
  let (r, st) ← Go.Phase2.GCM.gcmNew keyK 12 16
  match r with
  | .gcm g =>
      let h ← hRun g st
      return (h == Spec.AES.cipher 10 (Spec.AES.keyExpansion 4 10 keyK)
          ((List.replicate 16 (0 : UInt8)).take 16) &&
        h == Go.Phase2.AES.unhex "b83b533708bf535d0aa6e52980d53b78")
  | _ => none) == some true

/-! ## The call fuel

  A call `invoke gcmProg (callWith gcmProg (n + d)) f …` needs `d` units for
  the calls below `f`: `ghashMul` calls nothing, `updateBlocks` calls
  `ghashMul`, `ghash` reaches it through `ghashUpdate` and `updateBlocks`,
  and `EncryptBlockInternal` needs three (its theorem is stated at
  `m + 3`). Each guard runs `f` on inputs that take its deepest chain, and
  checks that it returns at `d` and stops with `.outOfFuel` at `d - 1`. -/

/-- The call fuel each function's call lemma is stated at. -/
def gcmDepth : List (String × Nat) :=
  [("ghashMul", 0), ("updateBlocks", 1), ("gcmInc32", 1), ("ghash", 3),
   ("gcmCounterCryptGeneric", 4), ("deriveCounterGeneric", 4), ("gcmAuthGeneric", 4),
   ("sealGeneric", 5), ("openGeneric", 5), ("gcmSeal", 6), ("gcmOpen", 6)]

/-- `f` returns at its depth and, one unit less, stops for want of fuel. -/
def depthExact (f : String) (args : List GoValue) (st : State) : Bool :=
  match gcmDepth.lookup f with
  | none => false
  | some d =>
      (match invoke gcmProg (callWith gcmProg d) f args st with
        | .ok _ => true
        | .error _ => false) &&
      (match d with
        | 0 => true
        | d' + 1 =>
            match invoke gcmProg (callWith gcmProg d') f args st with
            | .error .outOfFuel => true
            | _ => false)

/-- The `GCM` of test case 4's key and the state after `gcmNew`; `f` gets
    the pointer to it and the cell that comes next. -/
def withGcm (f : GoValue → Nat → State → Bool) : Bool :=
  match Go.Phase2.GCM.gcmNew keyK 12 16 with
  | some (.gcm g, st) => f g st.heap.length st
  | _ => false

/-- Sixteen bytes that are not all zero. -/
def blk16 : List UInt8 := (List.range 16).map (fun i => UInt8.ofNat (i + 1))

#guard withGcm fun _ c st =>
  depthExact "ghashMul" [.hptr c [], .hptr (c + 1) []]
    { st with heap := st.heap ++ [.arr (List.replicate 16 (feCell (1, 2))), feCell (3, 4)] }
#guard withGcm fun _ c st =>
  depthExact "updateBlocks" [.hptr c [], .hptr (c + 1) [], fullSlice (c + 2) 16]
    { st with heap := st.heap ++
      [.arr (List.replicate 16 (feCell (1, 2))), feCell (3, 4), byteCell blk16] }
#guard withGcm fun _ c st =>
  depthExact "gcmInc32" [.hptr c []] { st with heap := st.heap ++ [byteCell blk16] }
#guard withGcm fun _ c st =>
  depthExact "ghash" [.hptr c [], .hptr (c + 1) [], fullSlice (c + 3) 1]
    { st with heap := st.heap ++
      [byteCell (List.replicate 16 0), byteCell blk16, byteCell blk16, .arr [fullSlice (c + 2) 16]] }
#guard withGcm fun g c st =>
  match g with
  | .hptr gc gp =>
      depthExact "gcmCounterCryptGeneric"
        [.hptr gc (gp ++ [.fld "cipher"]), fullSlice c 16, fullSlice (c + 1) 16, .hptr (c + 2) []]
        { st with heap := st.heap ++ [byteCell (List.replicate 16 0), byteCell blk16, byteCell blk16] }
  | _ => false
#guard withGcm fun _ c st =>
  depthExact "deriveCounterGeneric" [.hptr c [], .hptr (c + 1) [], fullSlice (c + 2) 1]
    { st with heap := st.heap ++ [byteCell blk16, byteCell (List.replicate 16 0), byteCell [1]] }
#guard withGcm fun _ c st =>
  depthExact "gcmAuthGeneric"
    [fullSlice c 16, .hptr (c + 1) [], .hptr (c + 2) [], fullSlice (c + 3) 16, fullSlice (c + 4) 4]
    { st with heap := st.heap ++
      [byteCell (List.replicate 16 0), byteCell blk16, byteCell blk16, byteCell blk16,
       byteCell [1, 2, 3, 4]] }
#guard withGcm fun g _ st =>
  match sealSetup g ivK [0x61] aadA .separate st with
  | some (st1, out, nonce, pt, aad) =>
      depthExact "sealGeneric" [out, g, nonce, pt, aad] st1 &&
        depthExact "gcmSeal" [out, g, nonce, pt, aad] st1
  | none => false
#guard withGcm fun g c st =>
  let st1 := { st with heap := st.heap ++
    [byteCell [0], byteCell ivK, byteCell (blk16 ++ [0x61]), byteCell aadA] }
  let args := [fullSlice c 1, g, fullSlice (c + 1) 12, fullSlice (c + 2) 17, fullSlice (c + 3) 20]
  depthExact "openGeneric" args st1 && depthExact "gcmOpen" args st1

/-! ## The start state -/

/-- Where `startState` puts the package variables, most recent first: the
    eleven tables, `errOpen` in cell 11, `ghashReductionTable` in cell 12. -/
def gcmGlobalIdx : List (String × Nat) :=
  [("ghashReductionTable", 12), ("errOpen", 11), ("td3", 10), ("td2", 9), ("td1", 8), ("td0", 7),
   ("te3", 6), ("te2", 5), ("te1", 4), ("te0", 3), ("sbox1", 2), ("sbox0", 1), ("powx", 0)]

/-- `errOpen`, as cell 11 holds it. -/
def errCell : GoValue := .err (some "cipher: message authentication failed")

/-- `ghashReductionTable`, transcribed from reference/go1.24.7/aes/gcm/ghash.go. -/
def redTable : List UInt16 :=
  [0x0000, 0x1c20, 0x3840, 0x2460, 0x7080, 0x6ca0, 0x48c0, 0x54e0,
   0xe100, 0xfd20, 0xd940, 0xc560, 0x9180, 0x8da0, 0xa9c0, 0xb5e0]

/-- The heap of the start state. -/
def gcmCells : List GoValue := tableCells ++ [errCell, .arr (redTable.map .u16)]

#guard gcmGlobalIdx == [("ghashReductionTable", 12), ("errOpen", 11)] ++ tableGlobals
#guard (Go.Phase2.GCM.startState.map fun st => st.globals == gcmGlobalIdx) == some true
#guard (Go.Phase2.GCM.startState.map fun st => nth? st.heap 12 == some (.arr (redTable.map .u16)))
  == some true
#guard (Go.Phase2.GCM.startState.map fun st =>
  st.heap == gcmCells && st.env == [] && st.frames == [] && (st.store.arrays 0).size == 0)
  == some true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl gcmStartState_eq :
    Go.Phase2.GCM.startState = some (mkSt [] ⟨fun _ => #[]⟩ [] gcmCells gcmGlobalIdx)

/-! ## The invariant -/

/-- A state still holds the package variables: the tables (`TablesOK`), and
    `errOpen` and `ghashReductionTable` at their cells. -/
def GcmOK (hp : List GoValue) (g : List (String × Nat)) : Prop :=
  TablesOK hp g ∧ g.lookup "errOpen" = some 11 ∧ g.lookup "ghashReductionTable" = some 12 ∧
    nth? hp 11 = some errCell ∧ nth? hp 12 = some (.arr (redTable.map .u16))

#guard decide (∀ p ∈ tableIdx, gcmGlobalIdx.lookup p.1 = some p.2)
theorem gcmGlobalIdx_tables : ∀ p ∈ tableIdx, gcmGlobalIdx.lookup p.1 = some p.2 := by
  decide +kernel

#guard gcmGlobalIdx.lookup "errOpen" == some 11
theorem gcmGlobalIdx_errOpen : gcmGlobalIdx.lookup "errOpen" = some 11 := by decide +kernel

#guard gcmGlobalIdx.lookup "ghashReductionTable" == some 12
theorem gcmGlobalIdx_red : gcmGlobalIdx.lookup "ghashReductionTable" = some 12 := by
  decide +kernel

#guard tableCells.length == 11
theorem tableCells_length : tableCells.length = 11 := by decide +kernel

theorem gcmOK_cells : GcmOK gcmCells gcmGlobalIdx := by
  refine ⟨⟨gcmGlobalIdx_tables, ?_⟩, gcmGlobalIdx_errOpen, gcmGlobalIdx_red, ?_, ?_⟩
  · rw [gcmCells, List.take_append_of_le_length (by rw [tableCells_length]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [tableCells_length]; exact Nat.le_refl _)]
  · have h := nth?_append_right tableCells [errCell, .arr (redTable.map .u16)] 0
    rw [tableCells_length] at h
    exact h
  · have h := nth?_append_right tableCells [errCell, .arr (redTable.map .u16)] 1
    rw [tableCells_length] at h
    exact h

/-- The harness's start state holds the package variables. -/
theorem gcmOK_start {st : State} (h : Go.Phase2.GCM.startState = some st) :
    GcmOK st.heap st.globals := by
  rw [gcmStartState_eq] at h
  cases h
  exact gcmOK_cells

theorem GcmOK.tables {hp : List GoValue} {g : List (String × Nat)} (h : GcmOK hp g) :
    TablesOK hp g := h.1

/-- A heap whose first thirteen cells are those of a heap holding the
    package variables holds them too. -/
theorem GcmOK.of_take {hp hp' : List GoValue} {g : List (String × Nat)} (h : GcmOK hp g)
    (ht : hp'.take 13 = hp.take 13) : GcmOK hp' g := by
  have e : ∀ i, i < 13 → nth? hp' i = nth? hp i := fun i hi => by
    rw [nth?_eq_getElem?, nth?_eq_getElem?, ← List.getElem?_take_of_lt hi, ht,
      List.getElem?_take_of_lt hi]
  refine ⟨h.1.of_take ?_, h.2.1, h.2.2.1, by rw [e 11 (by omega)]; exact h.2.2.2.1,
    by rw [e 12 (by omega)]; exact h.2.2.2.2⟩
  have := congrArg (List.take 11) ht
  simpa [List.take_take] using this

/-- Cells appended keep the invariant. -/
theorem GcmOK.append {hp : List GoValue} {g : List (String × Nat)} (h : GcmOK hp g)
    (vs : List GoValue) : GcmOK (hp ++ vs) g := by
  have h12 := nth?_lt _ _ _ h.2.2.2.2
  refine ⟨h.1.append vs, h.2.1, h.2.2.1, ?_, ?_⟩
  · rw [nth?_append_left _ _ 11 (by omega)]; exact h.2.2.2.1
  · rw [nth?_append_left _ _ 12 h12]; exact h.2.2.2.2

/-- A change at a cell from 13 on keeps the invariant. -/
theorem GcmOK.write {hp hp' : List GoValue} {g : List (String × Nat)} (h : GcmOK hp g)
    (c : Nat) (q : List Step) (f : GoValue → Option GoValue) (hc : 13 ≤ c)
    (hm : modP (.arr hp) (.idx c :: q) f = some (.arr hp')) : GcmOK hp' g :=
  h.of_take (modP_heap_take hp hp' c q f 13 hc hm)

/-! ## Heaps that grow -/

/-- `hp'` is `hp` with cells appended. -/
def Grows (hp hp' : List GoValue) : Prop := hp.length ≤ hp'.length ∧ hp'.take hp.length = hp

theorem Grows.refl (hp : List GoValue) : Grows hp hp := ⟨Nat.le_refl _, List.take_length⟩

theorem Grows.trans {a b c : List GoValue} (h1 : Grows a b) (h2 : Grows b c) : Grows a c := by
  refine ⟨Nat.le_trans h1.1 h2.1, ?_⟩
  have := congrArg (List.take a.length) h2.2
  rw [List.take_take, Nat.min_eq_left h1.1] at this
  rw [this, h1.2]

theorem Grows.append (hp vs : List GoValue) : Grows hp (hp ++ vs) :=
  ⟨by simp, by simp⟩

end Go.Gate.GcmBody
