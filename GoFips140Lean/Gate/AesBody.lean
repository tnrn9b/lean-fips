/-
  Gate/AesBody.lean — the lowered bodies of the AES block cipher path, the
  program's lookups, the canonical start state and the table invariant.

  The functions of the path (Phase1/AesSrc.lean, and the two `byteorder`
  functions of Phase1/ByteorderSrc.lean) are computed by lowering parsed Go
  text; a proof that reduced them would reduce the translation every time.
  Here each body is written out once as a literal statement list, compared
  with the translation (`#guard`), and the two are proved equal by the
  kernel (`kernel_rfl`), so every later lemma is stated over the literal and
  never unfolds the translation.

  * `encryptBlockGeneric` and `decryptBlockGeneric`, split as the proofs
    consume them: the statements before the round loop (`encPre`), one
    middle round (`encRoundBody`), the loop (`encLoop`), the last round
    (`encLast`) and the final key XOR with the four stores (`encPost`);
    likewise `dec…`.
  * `expandKeyGeneric`: its three loops (`expLoop1`, `expLoop2`, `expLoop3`)
    and their bodies. The second loop ends by `break` (`expLoop2Body`).
  * The other functions as `…Body` lists, and `Block.BlockSize`
    (`blockSizeBody`).
  * Each function is found under its key (`lookup_*`), with its parameters
    and body as the literals, and passes the distinctness check the
    evaluator's lemmas ask for (`*_distinct`); the three counted loops pass
    `loopBoundSafe` (`encLoop_safe`, `decLoop_safe`, `expInner_safe`).
  * The harness's canonical start state is `canonSt`: an empty frame, and
    the heap holding only the eleven tables (`startState_eq`). `TablesOK`
    says a state still holds them: the eleven names look up to cells 0 to 10
    and the first eleven heap cells are the literal tables.
-/
import GoFips140Lean.Phase2.AESProg
import GoFips140Lean.Gate.AesTables
import GoFips140Lean.Compose.StateForm
import GoFips140Lean.Go.KernelRfl

namespace Go.Gate.AesBody

open Go Go.Phase2.AES Go.Phase1.Aes.Src Go.Gate.AesTables Go.Compose

/-! ## Shared pieces -/

/-- The expanded block: the round count and the two key schedules. -/
def bxT : GoType := .strct [("rounds", .int), ("enc", .array 60 .uint32), ("dec", .array 60 .uint32)]

/-- `Block`: it holds the expanded block. -/
def blockT : GoType := .strct [("block", .strct [("blockExpanded", bxT)])]

def newParams : List (String × GoType) := [("key", .slice .byte)]
def newOutlinedParams : List (String × GoType) := [("b", .ptr blockT), ("key", .slice .byte)]
def newBlockParams : List (String × GoType) := [("c", .ptr blockT), ("key", .slice .byte)]
def bxKeyParams : List (String × GoType) := [("c", .ptr bxT), ("key", .slice .byte)]
def wParams : List (String × GoType) := [("w", .uint32)]
def rksParams : List (String × GoType) := [("b", .ptr bxT)]
def cryptParams : List (String × GoType) :=
  [("c", .ptr bxT), ("dst", .slice .byte), ("src", .slice .byte)]
def blkCryptParams : List (String × GoType) :=
  [("c", .ptr blockT), ("dst", .slice .byte), ("src", .slice .byte)]
def blockSizeParams : List (String × GoType) := [("c", .ptr blockT)]
def beGetParams : List (String × GoType) := [("b", .slice .byte)]
def bePutParams : List (String × GoType) := [("b", .slice .byte), ("v", .uint32)]

/-! ## The bodies -/

/-- `subw`. -/
def subwBody : List GoStmt :=
  [.define "%t0" (.global "sbox0"),
   .define "%t1" (.load (.idx (.deref (.var "%t0")) (.bin .shr (.var "w") (.lit 24)))),
   .define "%t2" (.global "sbox0"),
   .define
     "%t3"
     (.load (.idx (.deref (.var "%t2")) (.bin .and (.bin .shr (.var "w") (.lit 16)) (.lit 255)))),
   .define "%t4" (.global "sbox0"),
   .define
     "%t5"
     (.load (.idx (.deref (.var "%t4")) (.bin .and (.bin .shr (.var "w") (.lit 8)) (.lit 255)))),
   .define "%t6" (.global "sbox0"),
   .define "%t7" (.load (.idx (.deref (.var "%t6")) (.bin .and (.var "w") (.lit 255)))),
   .ret
     (.bin
       .or
       (.bin
         .or
         (.bin
           .or
           (.bin .shl (.conv .uint32 (.var "%t1")) (.lit 24))
           (.bin .shl (.conv .uint32 (.var "%t3")) (.lit 16)))
         (.bin .shl (.conv .uint32 (.var "%t5")) (.lit 8)))
       (.conv .uint32 (.var "%t7")))]

/-- `rotw`. -/
def rotwBody : List GoStmt :=
  [.ret (.bin .or (.bin .shl (.var "w") (.lit 8)) (.bin .shr (.var "w") (.lit 24)))]

/-- `blockExpanded.roundKeysSize`. -/
def rksBody : List GoStmt :=
  [.ret (.bin .mul (.bin .add (.load (.fld (.deref (.var "b")) "rounds")) (.lit 1)) (.lit 4))]

/-- `New`. -/
def newBody : List GoStmt :=
  [.define "%t0" (.newObj blockT),
   .callTo (some (.var "%t1")) "newOutlined" [.var "%t0", .var "key"],
   .ret (.var "%t1")]

/-- `newOutlined`. -/
def newOutlinedBody : List GoStmt :=
  [.ifElse
     (.bin .eq (.len (.var "key")) (.lit 16))
     []
     [.ifElse
        (.bin .eq (.len (.var "key")) (.lit 24))
        []
        [.ifElse
           (.bin .eq (.len (.var "key")) (.lit 32))
           []
           [.ret
              (.strctLit
                [("%r0", .nilPtr),
                 ("%r1", .errOf "KeySizeError" (.conv .int (.len (.var "key"))))])]]],
   .callTo (some (.var "%t0")) "newBlock" [.var "b", .var "key"],
   .ret (.strctLit [("%r0", .var "%t0"), ("%r1", .errNil)])]

/-- `newBlock`. -/
def newBlockBody : List GoStmt :=
  [.call
     "newBlockExpanded"
     [.addr (.fld (.fld (.deref (.var "c")) "block") "blockExpanded"), .var "key"],
   .ret (.var "c")]

/-- `newBlockExpanded`. -/
def newBlockExpandedBody : List GoStmt :=
  [.ifElse
     (.bin .eq (.len (.var "key")) (.lit 16))
     [.store (.fld (.deref (.var "c")) "rounds") (.conv .int (.lit 10))]
     [.ifElse
        (.bin .eq (.len (.var "key")) (.lit 24))
        [.store (.fld (.deref (.var "c")) "rounds") (.conv .int (.lit 12))]
        [.ifElse
           (.bin .eq (.len (.var "key")) (.lit 32))
           [.store (.fld (.deref (.var "c")) "rounds") (.conv .int (.lit 14))]
           []]],
   .call "expandKeyGeneric" [.var "c", .var "key"]]

/-- `encryptBlock`. -/
def encryptBlockBody : List GoStmt :=
  [.call
     "encryptBlockGeneric"
     [.addr (.fld (.fld (.deref (.var "c")) "block") "blockExpanded"), .var "dst", .var "src"]]

/-- `decryptBlock`. -/
def decryptBlockBody : List GoStmt :=
  [.call
     "decryptBlockGeneric"
     [.addr (.fld (.fld (.deref (.var "c")) "block") "blockExpanded"), .var "dst", .var "src"]]

/-- `EncryptBlockInternal`. -/
def internalBody : List GoStmt :=
  [.call "encryptBlock" [.var "c", .var "dst", .var "src"]]

/-- `byteorder.BEUint32`. -/
def beUint32Body : List GoStmt :=
  [.define "%t0" (.index (.var "b") (.lit 3)),
   .ret
     (.bin
       .or
       (.bin
         .or
         (.bin
           .or
           (.conv .uint32 (.index (.var "b") (.lit 3)))
           (.bin .shl (.conv .uint32 (.index (.var "b") (.lit 2))) (.lit 8)))
         (.bin .shl (.conv .uint32 (.index (.var "b") (.lit 1))) (.lit 16)))
       (.bin .shl (.conv .uint32 (.index (.var "b") (.lit 0))) (.lit 24)))]

/-- `byteorder.BEPutUint32`. -/
def bePutUint32Body : List GoStmt :=
  [.define "%t0" (.index (.var "b") (.lit 3)),
   .store (.sliceIdx (.var "b") (.lit 0)) (.conv .byte (.bin .shr (.var "v") (.lit 24))),
   .store (.sliceIdx (.var "b") (.lit 1)) (.conv .byte (.bin .shr (.var "v") (.lit 16))),
   .store (.sliceIdx (.var "b") (.lit 2)) (.conv .byte (.bin .shr (.var "v") (.lit 8))),
   .store (.sliceIdx (.var "b") (.lit 3)) (.conv .byte (.var "v"))]

/-- The second key-expansion loop's body (it ends by `break`). -/
def expLoop2Body : List GoStmt :=
  [.callTo (some (.var "%t1")) "blockExpanded.roundKeysSize" [.var "c"],
   .ifElse (.bin .lt (.var "i") (.var "%t1")) [] [.brk],
   .define "t" (.load (.idx (.fld (.deref (.var "c")) "enc") (.bin .sub (.var "i") (.lit 1)))),
   .ifElse
     (.bin .eq (.bin .mod (.var "i") (.var "nk")) (.lit 0))
     [.callTo (some (.var "%t2")) "rotw" [.var "t"],
      .callTo (some (.var "%t3")) "subw" [.var "%t2"],
      .define "%t4" (.global "powx"),
      .define
        "%t5"
        (.load
          (.idx (.deref (.var "%t4")) (.bin .sub (.bin .div (.var "i") (.var "nk")) (.lit 1)))),
      .assign "t" (.bin .xor (.var "%t3") (.bin .shl (.conv .uint32 (.var "%t5")) (.lit 24)))]
     [.ifElse
        (.bin
          .and
          (.bin .gt (.var "nk") (.lit 6))
          (.bin .eq (.bin .mod (.var "i") (.var "nk")) (.lit 4)))
        [.callTo (some (.var "%t6")) "subw" [.var "t"], .assign "t" (.var "%t6")]
        []],
   .store
     (.idx (.fld (.deref (.var "c")) "enc") (.var "i"))
     (.bin
       .xor
       (.load (.idx (.fld (.deref (.var "c")) "enc") (.bin .sub (.var "i") (.var "nk"))))
       (.var "t")),
   .compound .add "i" (.lit 1)]

/-- The counted loop of 4 inside the third loop. -/
def expInner : List GoStmt :=
  [.define "x" (.load (.idx (.fld (.deref (.var "c")) "enc") (.bin .add (.var "ei") (.var "j")))),
   .ifElse
     (.bin
       .and
       (.bin .gt (.var "i") (.lit 0))
       (.bin .lt (.bin .add (.var "i") (.lit 4)) (.var "n")))
     [.define "%t8" (.global "sbox0"),
      .define "%t9" (.load (.idx (.deref (.var "%t8")) (.bin .shr (.var "x") (.lit 24)))),
      .define "%t10" (.global "td0"),
      .define "%t11" (.load (.idx (.deref (.var "%t10")) (.var "%t9"))),
      .define "%t12" (.global "sbox0"),
      .define
        "%t13"
        (.load
          (.idx (.deref (.var "%t12")) (.bin .and (.bin .shr (.var "x") (.lit 16)) (.lit 255)))),
      .define "%t14" (.global "td1"),
      .define "%t15" (.load (.idx (.deref (.var "%t14")) (.var "%t13"))),
      .define "%t16" (.global "sbox0"),
      .define
        "%t17"
        (.load
          (.idx (.deref (.var "%t16")) (.bin .and (.bin .shr (.var "x") (.lit 8)) (.lit 255)))),
      .define "%t18" (.global "td2"),
      .define "%t19" (.load (.idx (.deref (.var "%t18")) (.var "%t17"))),
      .define "%t20" (.global "sbox0"),
      .define "%t21" (.load (.idx (.deref (.var "%t20")) (.bin .and (.var "x") (.lit 255)))),
      .define "%t22" (.global "td3"),
      .define "%t23" (.load (.idx (.deref (.var "%t22")) (.var "%t21"))),
      .assign
        "x"
        (.bin
          .xor
          (.bin .xor (.bin .xor (.var "%t11") (.var "%t15")) (.var "%t19"))
          (.var "%t23"))]
     [],
   .store (.idx (.fld (.deref (.var "c")) "dec") (.bin .add (.var "i") (.var "j"))) (.var "x")]

/-- The third loop's body. -/
def expLoop3Body : List GoStmt :=
  [.define "ei" (.bin .sub (.bin .sub (.var "n") (.var "i")) (.lit 4)),
   .forCount "j" (.conv .int (.lit 4)) expInner,
   .compound .add "i" (.lit 4)]

/-- The first loop: the key words. -/
def expLoop1 : GoStmt :=
  .ifElse
    (.boolLit true)
    [.assign "i" (.conv .int (.lit 0)),
     .forCond
       (.bin .lt (.var "i") (.var "nk"))
       [.callTo
          (some (.var "%t0"))
          "byteorder.BEUint32"
          [.slice (.var "key") (.bin .mul (.lit 4) (.var "i")) (.len (.var "key"))],
        .store (.idx (.fld (.deref (.var "c")) "enc") (.var "i")) (.var "%t0"),
        .compound .add "i" (.lit 1)]]
    []

/-- The second loop. -/
def expLoop2 : GoStmt :=
  .ifElse (.boolLit true) [.forCond (.boolLit true) expLoop2Body] []

/-- The third loop. -/
def expLoop3 : GoStmt :=
  .ifElse
    (.boolLit true)
    [.define "i" (.conv .int (.lit 0)), .forCond (.bin .lt (.var "i") (.var "n")) expLoop3Body]
    []

/-- The statements of `encryptBlockGeneric` before the round loop. -/
def encPre : List GoStmt :=
  [.call "checkGenericIsExpected" [],
   .define "xk" (.slice (.addr (.fld (.deref (.var "c")) "enc")) (.lit 0) (.lit 60)),
   .define "%t0" (.index (.var "src") (.lit 15)),
   .callTo (some (.var "%t1")) "byteorder.BEUint32" [.slice (.var "src") (.lit 0) (.lit 4)],
   .define "s0" (.var "%t1"),
   .callTo (some (.var "%t2")) "byteorder.BEUint32" [.slice (.var "src") (.lit 4) (.lit 8)],
   .define "s1" (.var "%t2"),
   .callTo (some (.var "%t3")) "byteorder.BEUint32" [.slice (.var "src") (.lit 8) (.lit 12)],
   .define "s2" (.var "%t3"),
   .callTo (some (.var "%t4")) "byteorder.BEUint32" [.slice (.var "src") (.lit 12) (.lit 16)],
   .define "s3" (.var "%t4"),
   .compound .xor "s0" (.index (.var "xk") (.lit 0)),
   .compound .xor "s1" (.index (.var "xk") (.lit 1)),
   .compound .xor "s2" (.index (.var "xk") (.lit 2)),
   .compound .xor "s3" (.index (.var "xk") (.lit 3)),
   .define "k" (.conv .int (.lit 4)),
   .varDecl "t0" .uint32,
   .varDecl "t1" .uint32,
   .varDecl "t2" .uint32,
   .varDecl "t3" .uint32]

/-- One middle round. -/
def encRoundBody : List GoStmt :=
  [.define "%t5" (.global "te0"),
   .define
     "%t6"
     (.load (.idx (.deref (.var "%t5")) (.conv .uint8 (.bin .shr (.var "s0") (.lit 24))))),
   .define "%t7" (.global "te1"),
   .define
     "%t8"
     (.load (.idx (.deref (.var "%t7")) (.conv .uint8 (.bin .shr (.var "s1") (.lit 16))))),
   .define "%t9" (.global "te2"),
   .define
     "%t10"
     (.load (.idx (.deref (.var "%t9")) (.conv .uint8 (.bin .shr (.var "s2") (.lit 8))))),
   .define "%t11" (.global "te3"),
   .define "%t12" (.load (.idx (.deref (.var "%t11")) (.conv .uint8 (.var "s3")))),
   .assign
     "t0"
     (.bin
       .xor
       (.bin
         .xor
         (.bin
           .xor
           (.bin .xor (.index (.var "xk") (.bin .add (.var "k") (.lit 0))) (.var "%t6"))
           (.var "%t8"))
         (.var "%t10"))
       (.var "%t12")),
   .define "%t13" (.global "te0"),
   .define
     "%t14"
     (.load (.idx (.deref (.var "%t13")) (.conv .uint8 (.bin .shr (.var "s1") (.lit 24))))),
   .define "%t15" (.global "te1"),
   .define
     "%t16"
     (.load (.idx (.deref (.var "%t15")) (.conv .uint8 (.bin .shr (.var "s2") (.lit 16))))),
   .define "%t17" (.global "te2"),
   .define
     "%t18"
     (.load (.idx (.deref (.var "%t17")) (.conv .uint8 (.bin .shr (.var "s3") (.lit 8))))),
   .define "%t19" (.global "te3"),
   .define "%t20" (.load (.idx (.deref (.var "%t19")) (.conv .uint8 (.var "s0")))),
   .assign
     "t1"
     (.bin
       .xor
       (.bin
         .xor
         (.bin
           .xor
           (.bin .xor (.index (.var "xk") (.bin .add (.var "k") (.lit 1))) (.var "%t14"))
           (.var "%t16"))
         (.var "%t18"))
       (.var "%t20")),
   .define "%t21" (.global "te0"),
   .define
     "%t22"
     (.load (.idx (.deref (.var "%t21")) (.conv .uint8 (.bin .shr (.var "s2") (.lit 24))))),
   .define "%t23" (.global "te1"),
   .define
     "%t24"
     (.load (.idx (.deref (.var "%t23")) (.conv .uint8 (.bin .shr (.var "s3") (.lit 16))))),
   .define "%t25" (.global "te2"),
   .define
     "%t26"
     (.load (.idx (.deref (.var "%t25")) (.conv .uint8 (.bin .shr (.var "s0") (.lit 8))))),
   .define "%t27" (.global "te3"),
   .define "%t28" (.load (.idx (.deref (.var "%t27")) (.conv .uint8 (.var "s1")))),
   .assign
     "t2"
     (.bin
       .xor
       (.bin
         .xor
         (.bin
           .xor
           (.bin .xor (.index (.var "xk") (.bin .add (.var "k") (.lit 2))) (.var "%t22"))
           (.var "%t24"))
         (.var "%t26"))
       (.var "%t28")),
   .define "%t29" (.global "te0"),
   .define
     "%t30"
     (.load (.idx (.deref (.var "%t29")) (.conv .uint8 (.bin .shr (.var "s3") (.lit 24))))),
   .define "%t31" (.global "te1"),
   .define
     "%t32"
     (.load (.idx (.deref (.var "%t31")) (.conv .uint8 (.bin .shr (.var "s0") (.lit 16))))),
   .define "%t33" (.global "te2"),
   .define
     "%t34"
     (.load (.idx (.deref (.var "%t33")) (.conv .uint8 (.bin .shr (.var "s1") (.lit 8))))),
   .define "%t35" (.global "te3"),
   .define "%t36" (.load (.idx (.deref (.var "%t35")) (.conv .uint8 (.var "s2")))),
   .assign
     "t3"
     (.bin
       .xor
       (.bin
         .xor
         (.bin
           .xor
           (.bin .xor (.index (.var "xk") (.bin .add (.var "k") (.lit 3))) (.var "%t30"))
           (.var "%t32"))
         (.var "%t34"))
       (.var "%t36")),
   .compound .add "k" (.lit 4),
   .storeN
     [.var "s0", .var "s1", .var "s2", .var "s3"]
     [.var "t0", .var "t1", .var "t2", .var "t3"]]

/-- The middle rounds. -/
def encLoop : GoStmt :=
  .forCount "r" (.bin .sub (.load (.fld (.deref (.var "c")) "rounds")) (.lit 1)) encRoundBody

/-- The last round. -/
def encLast : List GoStmt :=
  [.define "%t37" (.global "sbox0"),
   .define "%t38" (.load (.idx (.deref (.var "%t37")) (.bin .shr (.var "t0") (.lit 24)))),
   .define "%t39" (.global "sbox0"),
   .define
     "%t40"
     (.load
       (.idx (.deref (.var "%t39")) (.bin .and (.bin .shr (.var "t1") (.lit 16)) (.lit 255)))),
   .define "%t41" (.global "sbox0"),
   .define
     "%t42"
     (.load
       (.idx (.deref (.var "%t41")) (.bin .and (.bin .shr (.var "t2") (.lit 8)) (.lit 255)))),
   .define "%t43" (.global "sbox0"),
   .define "%t44" (.load (.idx (.deref (.var "%t43")) (.bin .and (.var "t3") (.lit 255)))),
   .assign
     "s0"
     (.bin
       .or
       (.bin
         .or
         (.bin
           .or
           (.bin .shl (.conv .uint32 (.var "%t38")) (.lit 24))
           (.bin .shl (.conv .uint32 (.var "%t40")) (.lit 16)))
         (.bin .shl (.conv .uint32 (.var "%t42")) (.lit 8)))
       (.conv .uint32 (.var "%t44"))),
   .define "%t45" (.global "sbox0"),
   .define "%t46" (.load (.idx (.deref (.var "%t45")) (.bin .shr (.var "t1") (.lit 24)))),
   .define "%t47" (.global "sbox0"),
   .define
     "%t48"
     (.load
       (.idx (.deref (.var "%t47")) (.bin .and (.bin .shr (.var "t2") (.lit 16)) (.lit 255)))),
   .define "%t49" (.global "sbox0"),
   .define
     "%t50"
     (.load
       (.idx (.deref (.var "%t49")) (.bin .and (.bin .shr (.var "t3") (.lit 8)) (.lit 255)))),
   .define "%t51" (.global "sbox0"),
   .define "%t52" (.load (.idx (.deref (.var "%t51")) (.bin .and (.var "t0") (.lit 255)))),
   .assign
     "s1"
     (.bin
       .or
       (.bin
         .or
         (.bin
           .or
           (.bin .shl (.conv .uint32 (.var "%t46")) (.lit 24))
           (.bin .shl (.conv .uint32 (.var "%t48")) (.lit 16)))
         (.bin .shl (.conv .uint32 (.var "%t50")) (.lit 8)))
       (.conv .uint32 (.var "%t52"))),
   .define "%t53" (.global "sbox0"),
   .define "%t54" (.load (.idx (.deref (.var "%t53")) (.bin .shr (.var "t2") (.lit 24)))),
   .define "%t55" (.global "sbox0"),
   .define
     "%t56"
     (.load
       (.idx (.deref (.var "%t55")) (.bin .and (.bin .shr (.var "t3") (.lit 16)) (.lit 255)))),
   .define "%t57" (.global "sbox0"),
   .define
     "%t58"
     (.load
       (.idx (.deref (.var "%t57")) (.bin .and (.bin .shr (.var "t0") (.lit 8)) (.lit 255)))),
   .define "%t59" (.global "sbox0"),
   .define "%t60" (.load (.idx (.deref (.var "%t59")) (.bin .and (.var "t1") (.lit 255)))),
   .assign
     "s2"
     (.bin
       .or
       (.bin
         .or
         (.bin
           .or
           (.bin .shl (.conv .uint32 (.var "%t54")) (.lit 24))
           (.bin .shl (.conv .uint32 (.var "%t56")) (.lit 16)))
         (.bin .shl (.conv .uint32 (.var "%t58")) (.lit 8)))
       (.conv .uint32 (.var "%t60"))),
   .define "%t61" (.global "sbox0"),
   .define "%t62" (.load (.idx (.deref (.var "%t61")) (.bin .shr (.var "t3") (.lit 24)))),
   .define "%t63" (.global "sbox0"),
   .define
     "%t64"
     (.load
       (.idx (.deref (.var "%t63")) (.bin .and (.bin .shr (.var "t0") (.lit 16)) (.lit 255)))),
   .define "%t65" (.global "sbox0"),
   .define
     "%t66"
     (.load
       (.idx (.deref (.var "%t65")) (.bin .and (.bin .shr (.var "t1") (.lit 8)) (.lit 255)))),
   .define "%t67" (.global "sbox0"),
   .define "%t68" (.load (.idx (.deref (.var "%t67")) (.bin .and (.var "t2") (.lit 255)))),
   .assign
     "s3"
     (.bin
       .or
       (.bin
         .or
         (.bin
           .or
           (.bin .shl (.conv .uint32 (.var "%t62")) (.lit 24))
           (.bin .shl (.conv .uint32 (.var "%t64")) (.lit 16)))
         (.bin .shl (.conv .uint32 (.var "%t66")) (.lit 8)))
       (.conv .uint32 (.var "%t68")))]

/-- The final key XOR and the stores. -/
def encPost : List GoStmt :=
  [.compound .xor "s0" (.index (.var "xk") (.bin .add (.var "k") (.lit 0))),
   .compound .xor "s1" (.index (.var "xk") (.bin .add (.var "k") (.lit 1))),
   .compound .xor "s2" (.index (.var "xk") (.bin .add (.var "k") (.lit 2))),
   .compound .xor "s3" (.index (.var "xk") (.bin .add (.var "k") (.lit 3))),
   .define "%t69" (.index (.var "dst") (.lit 15)),
   .call "byteorder.BEPutUint32" [.slice (.var "dst") (.lit 0) (.lit 4), .var "s0"],
   .call "byteorder.BEPutUint32" [.slice (.var "dst") (.lit 4) (.lit 8), .var "s1"],
   .call "byteorder.BEPutUint32" [.slice (.var "dst") (.lit 8) (.lit 12), .var "s2"],
   .call "byteorder.BEPutUint32" [.slice (.var "dst") (.lit 12) (.lit 16), .var "s3"]]

/-- The statements of `decryptBlockGeneric` before the round loop. -/
def decPre : List GoStmt :=
  [.call "checkGenericIsExpected" [],
   .define "xk" (.slice (.addr (.fld (.deref (.var "c")) "dec")) (.lit 0) (.lit 60)),
   .define "%t0" (.index (.var "src") (.lit 15)),
   .callTo (some (.var "%t1")) "byteorder.BEUint32" [.slice (.var "src") (.lit 0) (.lit 4)],
   .define "s0" (.var "%t1"),
   .callTo (some (.var "%t2")) "byteorder.BEUint32" [.slice (.var "src") (.lit 4) (.lit 8)],
   .define "s1" (.var "%t2"),
   .callTo (some (.var "%t3")) "byteorder.BEUint32" [.slice (.var "src") (.lit 8) (.lit 12)],
   .define "s2" (.var "%t3"),
   .callTo (some (.var "%t4")) "byteorder.BEUint32" [.slice (.var "src") (.lit 12) (.lit 16)],
   .define "s3" (.var "%t4"),
   .compound .xor "s0" (.index (.var "xk") (.lit 0)),
   .compound .xor "s1" (.index (.var "xk") (.lit 1)),
   .compound .xor "s2" (.index (.var "xk") (.lit 2)),
   .compound .xor "s3" (.index (.var "xk") (.lit 3)),
   .define "k" (.conv .int (.lit 4)),
   .varDecl "t0" .uint32,
   .varDecl "t1" .uint32,
   .varDecl "t2" .uint32,
   .varDecl "t3" .uint32]

/-- One middle round. -/
def decRoundBody : List GoStmt :=
  [.define "%t5" (.global "td0"),
   .define
     "%t6"
     (.load (.idx (.deref (.var "%t5")) (.conv .uint8 (.bin .shr (.var "s0") (.lit 24))))),
   .define "%t7" (.global "td1"),
   .define
     "%t8"
     (.load (.idx (.deref (.var "%t7")) (.conv .uint8 (.bin .shr (.var "s3") (.lit 16))))),
   .define "%t9" (.global "td2"),
   .define
     "%t10"
     (.load (.idx (.deref (.var "%t9")) (.conv .uint8 (.bin .shr (.var "s2") (.lit 8))))),
   .define "%t11" (.global "td3"),
   .define "%t12" (.load (.idx (.deref (.var "%t11")) (.conv .uint8 (.var "s1")))),
   .assign
     "t0"
     (.bin
       .xor
       (.bin
         .xor
         (.bin
           .xor
           (.bin .xor (.index (.var "xk") (.bin .add (.var "k") (.lit 0))) (.var "%t6"))
           (.var "%t8"))
         (.var "%t10"))
       (.var "%t12")),
   .define "%t13" (.global "td0"),
   .define
     "%t14"
     (.load (.idx (.deref (.var "%t13")) (.conv .uint8 (.bin .shr (.var "s1") (.lit 24))))),
   .define "%t15" (.global "td1"),
   .define
     "%t16"
     (.load (.idx (.deref (.var "%t15")) (.conv .uint8 (.bin .shr (.var "s0") (.lit 16))))),
   .define "%t17" (.global "td2"),
   .define
     "%t18"
     (.load (.idx (.deref (.var "%t17")) (.conv .uint8 (.bin .shr (.var "s3") (.lit 8))))),
   .define "%t19" (.global "td3"),
   .define "%t20" (.load (.idx (.deref (.var "%t19")) (.conv .uint8 (.var "s2")))),
   .assign
     "t1"
     (.bin
       .xor
       (.bin
         .xor
         (.bin
           .xor
           (.bin .xor (.index (.var "xk") (.bin .add (.var "k") (.lit 1))) (.var "%t14"))
           (.var "%t16"))
         (.var "%t18"))
       (.var "%t20")),
   .define "%t21" (.global "td0"),
   .define
     "%t22"
     (.load (.idx (.deref (.var "%t21")) (.conv .uint8 (.bin .shr (.var "s2") (.lit 24))))),
   .define "%t23" (.global "td1"),
   .define
     "%t24"
     (.load (.idx (.deref (.var "%t23")) (.conv .uint8 (.bin .shr (.var "s1") (.lit 16))))),
   .define "%t25" (.global "td2"),
   .define
     "%t26"
     (.load (.idx (.deref (.var "%t25")) (.conv .uint8 (.bin .shr (.var "s0") (.lit 8))))),
   .define "%t27" (.global "td3"),
   .define "%t28" (.load (.idx (.deref (.var "%t27")) (.conv .uint8 (.var "s3")))),
   .assign
     "t2"
     (.bin
       .xor
       (.bin
         .xor
         (.bin
           .xor
           (.bin .xor (.index (.var "xk") (.bin .add (.var "k") (.lit 2))) (.var "%t22"))
           (.var "%t24"))
         (.var "%t26"))
       (.var "%t28")),
   .define "%t29" (.global "td0"),
   .define
     "%t30"
     (.load (.idx (.deref (.var "%t29")) (.conv .uint8 (.bin .shr (.var "s3") (.lit 24))))),
   .define "%t31" (.global "td1"),
   .define
     "%t32"
     (.load (.idx (.deref (.var "%t31")) (.conv .uint8 (.bin .shr (.var "s2") (.lit 16))))),
   .define "%t33" (.global "td2"),
   .define
     "%t34"
     (.load (.idx (.deref (.var "%t33")) (.conv .uint8 (.bin .shr (.var "s1") (.lit 8))))),
   .define "%t35" (.global "td3"),
   .define "%t36" (.load (.idx (.deref (.var "%t35")) (.conv .uint8 (.var "s0")))),
   .assign
     "t3"
     (.bin
       .xor
       (.bin
         .xor
         (.bin
           .xor
           (.bin .xor (.index (.var "xk") (.bin .add (.var "k") (.lit 3))) (.var "%t30"))
           (.var "%t32"))
         (.var "%t34"))
       (.var "%t36")),
   .compound .add "k" (.lit 4),
   .storeN
     [.var "s0", .var "s1", .var "s2", .var "s3"]
     [.var "t0", .var "t1", .var "t2", .var "t3"]]

/-- The middle rounds. -/
def decLoop : GoStmt :=
  .forCount "r" (.bin .sub (.load (.fld (.deref (.var "c")) "rounds")) (.lit 1)) decRoundBody

/-- The last round. -/
def decLast : List GoStmt :=
  [.define "%t37" (.global "sbox1"),
   .define "%t38" (.load (.idx (.deref (.var "%t37")) (.bin .shr (.var "t0") (.lit 24)))),
   .define "%t39" (.global "sbox1"),
   .define
     "%t40"
     (.load
       (.idx (.deref (.var "%t39")) (.bin .and (.bin .shr (.var "t3") (.lit 16)) (.lit 255)))),
   .define "%t41" (.global "sbox1"),
   .define
     "%t42"
     (.load
       (.idx (.deref (.var "%t41")) (.bin .and (.bin .shr (.var "t2") (.lit 8)) (.lit 255)))),
   .define "%t43" (.global "sbox1"),
   .define "%t44" (.load (.idx (.deref (.var "%t43")) (.bin .and (.var "t1") (.lit 255)))),
   .assign
     "s0"
     (.bin
       .or
       (.bin
         .or
         (.bin
           .or
           (.bin .shl (.conv .uint32 (.var "%t38")) (.lit 24))
           (.bin .shl (.conv .uint32 (.var "%t40")) (.lit 16)))
         (.bin .shl (.conv .uint32 (.var "%t42")) (.lit 8)))
       (.conv .uint32 (.var "%t44"))),
   .define "%t45" (.global "sbox1"),
   .define "%t46" (.load (.idx (.deref (.var "%t45")) (.bin .shr (.var "t1") (.lit 24)))),
   .define "%t47" (.global "sbox1"),
   .define
     "%t48"
     (.load
       (.idx (.deref (.var "%t47")) (.bin .and (.bin .shr (.var "t0") (.lit 16)) (.lit 255)))),
   .define "%t49" (.global "sbox1"),
   .define
     "%t50"
     (.load
       (.idx (.deref (.var "%t49")) (.bin .and (.bin .shr (.var "t3") (.lit 8)) (.lit 255)))),
   .define "%t51" (.global "sbox1"),
   .define "%t52" (.load (.idx (.deref (.var "%t51")) (.bin .and (.var "t2") (.lit 255)))),
   .assign
     "s1"
     (.bin
       .or
       (.bin
         .or
         (.bin
           .or
           (.bin .shl (.conv .uint32 (.var "%t46")) (.lit 24))
           (.bin .shl (.conv .uint32 (.var "%t48")) (.lit 16)))
         (.bin .shl (.conv .uint32 (.var "%t50")) (.lit 8)))
       (.conv .uint32 (.var "%t52"))),
   .define "%t53" (.global "sbox1"),
   .define "%t54" (.load (.idx (.deref (.var "%t53")) (.bin .shr (.var "t2") (.lit 24)))),
   .define "%t55" (.global "sbox1"),
   .define
     "%t56"
     (.load
       (.idx (.deref (.var "%t55")) (.bin .and (.bin .shr (.var "t1") (.lit 16)) (.lit 255)))),
   .define "%t57" (.global "sbox1"),
   .define
     "%t58"
     (.load
       (.idx (.deref (.var "%t57")) (.bin .and (.bin .shr (.var "t0") (.lit 8)) (.lit 255)))),
   .define "%t59" (.global "sbox1"),
   .define "%t60" (.load (.idx (.deref (.var "%t59")) (.bin .and (.var "t3") (.lit 255)))),
   .assign
     "s2"
     (.bin
       .or
       (.bin
         .or
         (.bin
           .or
           (.bin .shl (.conv .uint32 (.var "%t54")) (.lit 24))
           (.bin .shl (.conv .uint32 (.var "%t56")) (.lit 16)))
         (.bin .shl (.conv .uint32 (.var "%t58")) (.lit 8)))
       (.conv .uint32 (.var "%t60"))),
   .define "%t61" (.global "sbox1"),
   .define "%t62" (.load (.idx (.deref (.var "%t61")) (.bin .shr (.var "t3") (.lit 24)))),
   .define "%t63" (.global "sbox1"),
   .define
     "%t64"
     (.load
       (.idx (.deref (.var "%t63")) (.bin .and (.bin .shr (.var "t2") (.lit 16)) (.lit 255)))),
   .define "%t65" (.global "sbox1"),
   .define
     "%t66"
     (.load
       (.idx (.deref (.var "%t65")) (.bin .and (.bin .shr (.var "t1") (.lit 8)) (.lit 255)))),
   .define "%t67" (.global "sbox1"),
   .define "%t68" (.load (.idx (.deref (.var "%t67")) (.bin .and (.var "t0") (.lit 255)))),
   .assign
     "s3"
     (.bin
       .or
       (.bin
         .or
         (.bin
           .or
           (.bin .shl (.conv .uint32 (.var "%t62")) (.lit 24))
           (.bin .shl (.conv .uint32 (.var "%t64")) (.lit 16)))
         (.bin .shl (.conv .uint32 (.var "%t66")) (.lit 8)))
       (.conv .uint32 (.var "%t68")))]

/-- The final key XOR and the stores. -/
def decPost : List GoStmt :=
  [.compound .xor "s0" (.index (.var "xk") (.bin .add (.var "k") (.lit 0))),
   .compound .xor "s1" (.index (.var "xk") (.bin .add (.var "k") (.lit 1))),
   .compound .xor "s2" (.index (.var "xk") (.bin .add (.var "k") (.lit 2))),
   .compound .xor "s3" (.index (.var "xk") (.bin .add (.var "k") (.lit 3))),
   .define "%t69" (.index (.var "dst") (.lit 15)),
   .call "byteorder.BEPutUint32" [.slice (.var "dst") (.lit 0) (.lit 4), .var "s0"],
   .call "byteorder.BEPutUint32" [.slice (.var "dst") (.lit 4) (.lit 8), .var "s1"],
   .call "byteorder.BEPutUint32" [.slice (.var "dst") (.lit 8) (.lit 12), .var "s2"],
   .call "byteorder.BEPutUint32" [.slice (.var "dst") (.lit 12) (.lit 16), .var "s3"]]

/-- `encryptBlockGeneric`: 66 statements. -/
def encBody : List GoStmt := encPre ++ [encLoop] ++ encLast ++ encPost

/-- `decryptBlockGeneric`: 66 statements. -/
def decBody : List GoStmt := decPre ++ [decLoop] ++ decLast ++ decPost

/-- `expandKeyGeneric`: the check call, `var i int`, `nk := len(key) / 4`, the
    three loops with the `roundKeysSize` call between the second and the
    third. -/
def expandBody : List GoStmt :=
  [ .call "checkGenericIsExpected" []
  , .varDecl "i" .int
  , .define "nk" (.bin .div (.len (.var "key")) (.lit 4))
  , expLoop1
  , expLoop2
  , .callTo (some (.var "%t7")) "blockExpanded.roundKeysSize" [.var "c"]
  , .define "n" (.var "%t7")
  , expLoop3 ]

/-- `Block.BlockSize`: `return 16`. -/
def blockSizeBody : List GoStmt := [.ret (.conv .int (.lit 16))]

#guard encPre.length == 20 && encRoundBody.length == 38 && encLast.length == 36
  && encPost.length == 9
#guard decPre.length == 20 && decRoundBody.length == 38 && decLast.length == 36
  && decPost.length == 9
#guard encBody.length == 66 && decBody.length == 66 && expandBody.length == 8
  && blockSizeBody.length == 1

/-! ## The translation is the literal

  Each claim is checked by evaluation (`#guard`), then proved by the kernel
  (`kernel_rfl`). -/

#guard newFn.params == newParams && newFn.body == newBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl newFn_eq :
    newFn = { params := newParams, body := newBody }

#guard newOutlinedFn.params == newOutlinedParams && newOutlinedFn.body == newOutlinedBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl newOutlinedFn_eq :
    newOutlinedFn = { params := newOutlinedParams, body := newOutlinedBody }

#guard newBlockFn.params == newBlockParams && newBlockFn.body == newBlockBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl newBlockFn_eq :
    newBlockFn = { params := newBlockParams, body := newBlockBody }

#guard newBlockExpandedFn.params == bxKeyParams && newBlockExpandedFn.body == newBlockExpandedBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl newBlockExpandedFn_eq :
    newBlockExpandedFn = { params := bxKeyParams, body := newBlockExpandedBody }

#guard expandKeyGenericFn.params == bxKeyParams && expandKeyGenericFn.body == expandBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl expandKeyGenericFn_eq :
    expandKeyGenericFn = { params := bxKeyParams, body := expandBody }

#guard subwFn.params == wParams && subwFn.body == subwBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl subwFn_eq :
    subwFn = { params := wParams, body := subwBody }

#guard rotwFn.params == wParams && rotwFn.body == rotwBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl rotwFn_eq :
    rotwFn = { params := wParams, body := rotwBody }

#guard blockExpandedRoundKeysSizeFn.params == rksParams && blockExpandedRoundKeysSizeFn.body == rksBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl blockExpandedRoundKeysSizeFn_eq :
    blockExpandedRoundKeysSizeFn = { params := rksParams, body := rksBody }

#guard encryptBlockFn.params == blkCryptParams && encryptBlockFn.body == encryptBlockBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl encryptBlockFn_eq :
    encryptBlockFn = { params := blkCryptParams, body := encryptBlockBody }

#guard decryptBlockFn.params == blkCryptParams && decryptBlockFn.body == decryptBlockBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl decryptBlockFn_eq :
    decryptBlockFn = { params := blkCryptParams, body := decryptBlockBody }

#guard encryptBlockGenericFn.params == cryptParams && encryptBlockGenericFn.body == encBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl encryptBlockGenericFn_eq :
    encryptBlockGenericFn = { params := cryptParams, body := encBody }

#guard decryptBlockGenericFn.params == cryptParams && decryptBlockGenericFn.body == decBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl decryptBlockGenericFn_eq :
    decryptBlockGenericFn = { params := cryptParams, body := decBody }

#guard checkGenericIsExpectedFn.params == [] && checkGenericIsExpectedFn.body == []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl checkGenericIsExpectedFn_eq :
    checkGenericIsExpectedFn = { params := [], body := [] }

#guard encryptBlockInternalFn.params == blkCryptParams && encryptBlockInternalFn.body == internalBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl encryptBlockInternalFn_eq :
    encryptBlockInternalFn = { params := blkCryptParams, body := internalBody }

#guard blockBlockSizeFn.params == blockSizeParams && blockBlockSizeFn.body == blockSizeBody
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl blockBlockSizeFn_eq :
    blockBlockSizeFn = { params := blockSizeParams, body := blockSizeBody }

#guard Go.Phase1.Byteorder.byteorderBEUint32Fn.params == beGetParams && Go.Phase1.Byteorder.byteorderBEUint32Fn.body == beUint32Body
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl byteorderBEUint32Fn_eq :
    Go.Phase1.Byteorder.byteorderBEUint32Fn = { params := beGetParams, body := beUint32Body }

#guard Go.Phase1.Byteorder.byteorderBEPutUint32Fn.params == bePutParams && Go.Phase1.Byteorder.byteorderBEPutUint32Fn.body == bePutUint32Body
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl byteorderBEPutUint32Fn_eq :
    Go.Phase1.Byteorder.byteorderBEPutUint32Fn = { params := bePutParams, body := bePutUint32Body }

/-! ## The program's functions

  `aesProg.lookup` reaches each entry without unfolding the function it
  holds, so the kernel checks these by comparing names only. -/

/-- `GoFunc`s as the `#guard`s compare them: field by field. -/
def sameFn : Option GoFunc → Option GoFunc → Bool
  | some f, some g => f.params == g.params && f.body == g.body
  | none, none => true
  | _, _ => false

#guard sameFn (aesProg.lookup "New") (some newFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_new_raw :
    aesProg.lookup "New" = some newFn

theorem lookup_new :
    aesProg.lookup "New" = some { params := newParams, body := newBody } := by rw [lookup_new_raw, newFn_eq]

#guard sameFn (aesProg.lookup "newOutlined") (some newOutlinedFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_newOutlined_raw :
    aesProg.lookup "newOutlined" = some newOutlinedFn

theorem lookup_newOutlined :
    aesProg.lookup "newOutlined" = some { params := newOutlinedParams, body := newOutlinedBody } := by rw [lookup_newOutlined_raw, newOutlinedFn_eq]

#guard sameFn (aesProg.lookup "newBlock") (some newBlockFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_newBlock_raw :
    aesProg.lookup "newBlock" = some newBlockFn

theorem lookup_newBlock :
    aesProg.lookup "newBlock" = some { params := newBlockParams, body := newBlockBody } := by rw [lookup_newBlock_raw, newBlockFn_eq]

#guard sameFn (aesProg.lookup "newBlockExpanded") (some newBlockExpandedFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_newBlockExpanded_raw :
    aesProg.lookup "newBlockExpanded" = some newBlockExpandedFn

theorem lookup_newBlockExpanded :
    aesProg.lookup "newBlockExpanded" = some { params := bxKeyParams, body := newBlockExpandedBody } := by rw [lookup_newBlockExpanded_raw, newBlockExpandedFn_eq]

#guard sameFn (aesProg.lookup "expandKeyGeneric") (some expandKeyGenericFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_expandKeyGeneric_raw :
    aesProg.lookup "expandKeyGeneric" = some expandKeyGenericFn

theorem lookup_expandKeyGeneric :
    aesProg.lookup "expandKeyGeneric" = some { params := bxKeyParams, body := expandBody } := by rw [lookup_expandKeyGeneric_raw, expandKeyGenericFn_eq]

#guard sameFn (aesProg.lookup "subw") (some subwFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_subw_raw :
    aesProg.lookup "subw" = some subwFn

theorem lookup_subw :
    aesProg.lookup "subw" = some { params := wParams, body := subwBody } := by rw [lookup_subw_raw, subwFn_eq]

#guard sameFn (aesProg.lookup "rotw") (some rotwFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_rotw_raw :
    aesProg.lookup "rotw" = some rotwFn

theorem lookup_rotw :
    aesProg.lookup "rotw" = some { params := wParams, body := rotwBody } := by rw [lookup_rotw_raw, rotwFn_eq]

#guard sameFn (aesProg.lookup "blockExpanded.roundKeysSize") (some blockExpandedRoundKeysSizeFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_roundKeysSize_raw :
    aesProg.lookup "blockExpanded.roundKeysSize" = some blockExpandedRoundKeysSizeFn

theorem lookup_roundKeysSize :
    aesProg.lookup "blockExpanded.roundKeysSize" = some { params := rksParams, body := rksBody } := by rw [lookup_roundKeysSize_raw, blockExpandedRoundKeysSizeFn_eq]

#guard sameFn (aesProg.lookup "encryptBlock") (some encryptBlockFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_encryptBlock_raw :
    aesProg.lookup "encryptBlock" = some encryptBlockFn

theorem lookup_encryptBlock :
    aesProg.lookup "encryptBlock" = some { params := blkCryptParams, body := encryptBlockBody } := by rw [lookup_encryptBlock_raw, encryptBlockFn_eq]

#guard sameFn (aesProg.lookup "decryptBlock") (some decryptBlockFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_decryptBlock_raw :
    aesProg.lookup "decryptBlock" = some decryptBlockFn

theorem lookup_decryptBlock :
    aesProg.lookup "decryptBlock" = some { params := blkCryptParams, body := decryptBlockBody } := by rw [lookup_decryptBlock_raw, decryptBlockFn_eq]

#guard sameFn (aesProg.lookup "encryptBlockGeneric") (some encryptBlockGenericFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_encryptBlockGeneric_raw :
    aesProg.lookup "encryptBlockGeneric" = some encryptBlockGenericFn

theorem lookup_encryptBlockGeneric :
    aesProg.lookup "encryptBlockGeneric" = some { params := cryptParams, body := encBody } := by rw [lookup_encryptBlockGeneric_raw, encryptBlockGenericFn_eq]

#guard sameFn (aesProg.lookup "decryptBlockGeneric") (some decryptBlockGenericFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_decryptBlockGeneric_raw :
    aesProg.lookup "decryptBlockGeneric" = some decryptBlockGenericFn

theorem lookup_decryptBlockGeneric :
    aesProg.lookup "decryptBlockGeneric" = some { params := cryptParams, body := decBody } := by rw [lookup_decryptBlockGeneric_raw, decryptBlockGenericFn_eq]

#guard sameFn (aesProg.lookup "checkGenericIsExpected") (some checkGenericIsExpectedFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_checkGenericIsExpected_raw :
    aesProg.lookup "checkGenericIsExpected" = some checkGenericIsExpectedFn

theorem lookup_checkGenericIsExpected :
    aesProg.lookup "checkGenericIsExpected" = some { params := [], body := [] } := by rw [lookup_checkGenericIsExpected_raw, checkGenericIsExpectedFn_eq]

#guard sameFn (aesProg.lookup "EncryptBlockInternal") (some encryptBlockInternalFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_encryptBlockInternal_raw :
    aesProg.lookup "EncryptBlockInternal" = some encryptBlockInternalFn

theorem lookup_encryptBlockInternal :
    aesProg.lookup "EncryptBlockInternal" = some { params := blkCryptParams, body := internalBody } := by rw [lookup_encryptBlockInternal_raw, encryptBlockInternalFn_eq]

#guard sameFn (aesProg.lookup "Block.BlockSize") (some blockBlockSizeFn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_blockSize_raw :
    aesProg.lookup "Block.BlockSize" = some blockBlockSizeFn

theorem lookup_blockSize :
    aesProg.lookup "Block.BlockSize" = some { params := blockSizeParams, body := blockSizeBody } := by rw [lookup_blockSize_raw, blockBlockSizeFn_eq]

#guard sameFn (aesProg.lookup "byteorder.BEUint32") (some Go.Phase1.Byteorder.byteorderBEUint32Fn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_beUint32_raw :
    aesProg.lookup "byteorder.BEUint32" = some Go.Phase1.Byteorder.byteorderBEUint32Fn

theorem lookup_beUint32 :
    aesProg.lookup "byteorder.BEUint32" = some { params := beGetParams, body := beUint32Body } := by rw [lookup_beUint32_raw, byteorderBEUint32Fn_eq]

#guard sameFn (aesProg.lookup "byteorder.BEPutUint32") (some Go.Phase1.Byteorder.byteorderBEPutUint32Fn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl lookup_bePutUint32_raw :
    aesProg.lookup "byteorder.BEPutUint32" = some Go.Phase1.Byteorder.byteorderBEPutUint32Fn

theorem lookup_bePutUint32 :
    aesProg.lookup "byteorder.BEPutUint32" = some { params := bePutParams, body := bePutUint32Body } := by rw [lookup_bePutUint32_raw, byteorderBEPutUint32Fn_eq]

/-! ## Distinct names, and the counted loops -/

#guard (allDistinct (newParams.map Prod.fst) && addrShadowFree (newParams.map Prod.fst) newBody) == true
theorem new_distinct :
    (allDistinct (newParams.map Prod.fst) && addrShadowFree (newParams.map Prod.fst) newBody) = true := by decide

#guard (allDistinct (newOutlinedParams.map Prod.fst) && addrShadowFree (newOutlinedParams.map Prod.fst) newOutlinedBody) == true
theorem newOutlined_distinct :
    (allDistinct (newOutlinedParams.map Prod.fst) && addrShadowFree (newOutlinedParams.map Prod.fst) newOutlinedBody) = true := by decide

#guard (allDistinct (newBlockParams.map Prod.fst) && addrShadowFree (newBlockParams.map Prod.fst) newBlockBody) == true
theorem newBlock_distinct :
    (allDistinct (newBlockParams.map Prod.fst) && addrShadowFree (newBlockParams.map Prod.fst) newBlockBody) = true := by decide

#guard (allDistinct (bxKeyParams.map Prod.fst) && addrShadowFree (bxKeyParams.map Prod.fst) newBlockExpandedBody) == true
theorem newBlockExpanded_distinct :
    (allDistinct (bxKeyParams.map Prod.fst) && addrShadowFree (bxKeyParams.map Prod.fst) newBlockExpandedBody) = true := by decide

#guard (allDistinct (bxKeyParams.map Prod.fst) && addrShadowFree (bxKeyParams.map Prod.fst) expandBody) == true
theorem expandKeyGeneric_distinct :
    (allDistinct (bxKeyParams.map Prod.fst) && addrShadowFree (bxKeyParams.map Prod.fst) expandBody) = true := by decide

#guard (allDistinct (wParams.map Prod.fst) && addrShadowFree (wParams.map Prod.fst) subwBody) == true
theorem subw_distinct :
    (allDistinct (wParams.map Prod.fst) && addrShadowFree (wParams.map Prod.fst) subwBody) = true := by decide

#guard (allDistinct (wParams.map Prod.fst) && addrShadowFree (wParams.map Prod.fst) rotwBody) == true
theorem rotw_distinct :
    (allDistinct (wParams.map Prod.fst) && addrShadowFree (wParams.map Prod.fst) rotwBody) = true := by decide

#guard (allDistinct (rksParams.map Prod.fst) && addrShadowFree (rksParams.map Prod.fst) rksBody) == true
theorem roundKeysSize_distinct :
    (allDistinct (rksParams.map Prod.fst) && addrShadowFree (rksParams.map Prod.fst) rksBody) = true := by decide

#guard (allDistinct (blkCryptParams.map Prod.fst) && addrShadowFree (blkCryptParams.map Prod.fst) encryptBlockBody) == true
theorem encryptBlock_distinct :
    (allDistinct (blkCryptParams.map Prod.fst) && addrShadowFree (blkCryptParams.map Prod.fst) encryptBlockBody) = true := by decide

#guard (allDistinct (blkCryptParams.map Prod.fst) && addrShadowFree (blkCryptParams.map Prod.fst) decryptBlockBody) == true
theorem decryptBlock_distinct :
    (allDistinct (blkCryptParams.map Prod.fst) && addrShadowFree (blkCryptParams.map Prod.fst) decryptBlockBody) = true := by decide

#guard (allDistinct (cryptParams.map Prod.fst) && addrShadowFree (cryptParams.map Prod.fst) encBody) == true
theorem encryptBlockGeneric_distinct :
    (allDistinct (cryptParams.map Prod.fst) && addrShadowFree (cryptParams.map Prod.fst) encBody) = true := by decide

#guard (allDistinct (cryptParams.map Prod.fst) && addrShadowFree (cryptParams.map Prod.fst) decBody) == true
theorem decryptBlockGeneric_distinct :
    (allDistinct (cryptParams.map Prod.fst) && addrShadowFree (cryptParams.map Prod.fst) decBody) = true := by decide

#guard (allDistinct (blkCryptParams.map Prod.fst) && addrShadowFree (blkCryptParams.map Prod.fst) internalBody) == true
theorem encryptBlockInternal_distinct :
    (allDistinct (blkCryptParams.map Prod.fst) && addrShadowFree (blkCryptParams.map Prod.fst) internalBody) = true := by decide

#guard (allDistinct (blockSizeParams.map Prod.fst) && addrShadowFree (blockSizeParams.map Prod.fst) blockSizeBody) == true
theorem blockSize_distinct :
    (allDistinct (blockSizeParams.map Prod.fst) && addrShadowFree (blockSizeParams.map Prod.fst) blockSizeBody) = true := by decide

#guard (allDistinct (beGetParams.map Prod.fst) && addrShadowFree (beGetParams.map Prod.fst) beUint32Body) == true
theorem beUint32_distinct :
    (allDistinct (beGetParams.map Prod.fst) && addrShadowFree (beGetParams.map Prod.fst) beUint32Body) = true := by decide

#guard (allDistinct (bePutParams.map Prod.fst) && addrShadowFree (bePutParams.map Prod.fst) bePutUint32Body) == true
theorem bePutUint32_distinct :
    (allDistinct (bePutParams.map Prod.fst) && addrShadowFree (bePutParams.map Prod.fst) bePutUint32Body) = true := by decide

#guard loopBoundSafe "r" (.bin .sub (.load (.fld (.deref (.var "c")) "rounds")) (.lit 1)) encRoundBody == true
theorem encLoop_safe :
    loopBoundSafe "r" (.bin .sub (.load (.fld (.deref (.var "c")) "rounds")) (.lit 1)) encRoundBody = true := by decide +kernel

#guard loopBoundSafe "r" (.bin .sub (.load (.fld (.deref (.var "c")) "rounds")) (.lit 1)) decRoundBody == true
theorem decLoop_safe :
    loopBoundSafe "r" (.bin .sub (.load (.fld (.deref (.var "c")) "rounds")) (.lit 1)) decRoundBody = true := by decide +kernel

#guard loopBoundSafe "j" (.conv .int (.lit 4)) expInner == true
theorem expInner_safe :
    loopBoundSafe "j" (.conv .int (.lit 4)) expInner = true := by decide +kernel

/-! ## The canonical start state -/

/-- Where `startState` puts the tables: the package variables, most recent
    first. -/
def tableGlobals : List (String × Nat) :=
  [("td3", 10), ("td2", 9), ("td1", 8), ("td0", 7), ("te3", 6), ("te2", 5), ("te1", 4),
   ("te0", 3), ("sbox1", 2), ("sbox0", 1), ("powx", 0)]

/-- The same, in cell order. -/
def tableIdx : List (String × Nat) := tableGlobals.reverse

/-- The harness's start state: an empty frame, the eleven tables in heap
    cells 0 to 10, and nothing else. -/
def canonSt : State := mkSt [] ⟨fun _ => #[]⟩ [] tableCells tableGlobals

#guard tableCells.length == 11
#guard tableIdx == [("powx", 0), ("sbox0", 1), ("sbox1", 2), ("te0", 3), ("te1", 4), ("te2", 5),
  ("te3", 6), ("td0", 7), ("td1", 8), ("td2", 9), ("td3", 10)]

-- `startState = some canonSt`, field by field: `State` has no `BEq`, its
-- store being a function (both stores are `fun _ => #[]`). The guard
-- compares the store at index 0 only; the `kernel_rfl`s below compare the
-- whole function.
#guard match startState with
  | some st => st.env == [] && st.frames == [] && st.heap == tableCells
      && st.globals == tableGlobals && (st.store.arrays 0).size == 0
  | none => false

#guard (startState.map fun st => st.heap == tableCells && st.globals == tableGlobals && st.env == [] && st.frames == []) == some true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl startState_eq :
    startState = some canonSt

#guard (startState.map fun st => st.heap == tableCells && st.globals == tableGlobals && st.env == [] && st.frames == []) == some true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
kernel_rfl startState_eq_cells :
    startState = some (mkSt [] ⟨fun _ => #[]⟩ [] tableCells tableGlobals)

/-! ## The table invariant -/

/-- A state still holds the tables: the eleven names look up to their cells,
    and the first eleven heap cells are the literal tables. -/
def TablesOK (hp : List GoValue) (g : List (String × Nat)) : Prop :=
  (∀ p ∈ tableIdx, g.lookup p.1 = some p.2) ∧ hp.take 11 = tableCells

#guard decide (∀ p ∈ tableIdx, tableGlobals.lookup p.1 = some p.2)
#guard decide (tableCells.length ≤ 11)
theorem tablesOK_canon :
    TablesOK tableCells tableGlobals := by
  refine ⟨?_, ?_⟩
  · decide
  · exact List.take_of_length_le (by decide)

theorem TablesOK.lookup {hp : List GoValue} {g : List (String × Nat)} (h : TablesOK hp g) (x : String) (c : Nat) (hx : (x, c) ∈ tableIdx) :
    g.lookup x = some c := h.1 _ hx

theorem TablesOK.cell {hp : List GoValue} {g : List (String × Nat)} (h : TablesOK hp g) (i : Nat) (hi : i < 11) :
    nth? hp i = nth? tableCells i := by
  rw [nth?_eq_getElem?, nth?_eq_getElem?, ← h.2, List.getElem?_take_of_lt hi]

#guard decide (tableCells.length = 11)
theorem TablesOK.length_le {hp : List GoValue} {g : List (String × Nat)} (h : TablesOK hp g) :
    11 ≤ hp.length := by
  have h1 := congrArg List.length h.2
  have h2 : tableCells.length = 11 := by decide
  rw [List.length_take, h2] at h1
  omega

theorem TablesOK.append {hp : List GoValue} {g : List (String × Nat)} (h : TablesOK hp g) (vs : List GoValue) :
    TablesOK (hp ++ vs) g := ⟨h.1, by rw [List.take_append_of_le_length (TablesOK.length_le h)]; exact h.2⟩

theorem TablesOK.of_take {hp hp' : List GoValue} {g : List (String × Nat)} (h : TablesOK hp g) (ht : hp'.take 11 = hp.take 11) :
    TablesOK hp' g := ⟨h.1, by rw [ht]; exact h.2⟩

/-- A `setNth?` at position `i` (the heap write of the evaluator's
    `writeLoc`) keeps the first `n ≤ i` elements. -/
theorem setNth?_take {α : Type} (l : List α) (i n : Nat) (b : α) (l' : List α) (h : setNth? l i b = some l') (hn : n ≤ i) :
    l'.take n = l.take n := by
  induction l generalizing i n l' with
  | nil => simp [setNth?] at h
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [setNth?, Option.some.injEq] at h
      subst h
      have : n = 0 := by omega
      subst this
      simp
    | succ i =>
      cases h2 : setNth? as i b with
      | none => simp [setNth?, h2] at h
      | some t =>
        simp only [setNth?, h2, Option.map_some, Option.some.injEq] at h
        subst h
        cases n with
        | zero => simp
        | succ n => simp [ih i n t h2 (by omega)]

/-- A change at a path below heap cell `c` (a `writeLoc` to `(c, q)`, which
    puts the cell back by `setNth?`) keeps the first `n ≤ c` cells. -/
theorem modP_heap_take (hp hp' : List GoValue) (c : Nat) (q : List Step) (f : GoValue → Option GoValue) (n : Nat) (hc : n ≤ c) (hm : modP (.arr hp) (.idx c :: q) f = some (.arr hp')) :
    hp'.take n = hp.take n := by
  rcases modP_cons hm with ⟨es, i, x, e, es', h1, h2, h3, h4, h5, h6⟩ | ⟨fs, g, x, e, fs', h1, _⟩
  · injection h1 with h1
    subst h1
    injection h2 with h2
    subst h2
    injection h6 with h6
    subst h6
    exact setNth?_take hp c n e hp' h5 hc
  · cases h1

/-- The harness's start state holds the tables. -/
theorem tablesOK_start {st : State} (h : startState = some st) : TablesOK st.heap st.globals := by
  rw [startState_eq] at h
  cases h
  exact tablesOK_canon

end Go.Gate.AesBody
