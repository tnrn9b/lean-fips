import GoFips140Lean.Go.Sexp
import GoFips140Lean.Fips140.SubtleSrc

/-! # The s-expression printer

`Go.stmtsToSexp` renders a derived `<name>Ast` (the evaluated tree). Until
Phase 1 this was the format `go-oracle asts` produced; the oracle now compares
the SURFACE printer `Go.Surface.stmtsToSexp`, pinned in `Tests/Lower.lean`.
These guards pin the evaluated printer by hand, one per function, written
from the matching `#guard` in `Tests/Derived.lean` and not from the printer's
own output.

The grammar:

    type ::= byte | uint8 | uint32 | uint64 | int32 | int64 | int | (slice type)
    op   ::= xor | and | or | andnot | add | sub | mul | shl | shr
           | eq | ne | lt | le | gt | ge
    expr ::= (lit N) | (var "x") | (bnot e) | (neg e) | (bin op e e)
           | (conv type e) | (index e e) | (len e) | (min e e)
    stmt ::= (vardecl "x" type) | (define "x" e) | (assign "x" e)
           | (assignidx e e e) | (compound op "x" e) | (ifreturn e e)
           | (ifpanic e "msg") | (forcount "i" e (stmt ...)) | (ret e)
           | (retvoid)

No theorems live here or in `Sexp.lean`. -/

open Go.Fips140.Subtle.Src

#guard Go.stmtsToSexp byteEqAst =
  "((ret (conv int (bin shr (bin sub (conv uint32 (bin xor (var \"x\") (var \"y\"))) (lit 1)) (lit 31)))))"

#guard Go.stmtsToSexp eqAst =
  "((ret (conv int (bin shr (bin sub (conv uint64 (conv uint32 (bin xor (var \"x\") (var \"y\")))) (lit 1)) (lit 63)))))"

#guard Go.stmtsToSexp selectAst =
  "((ret (bin or (bin and (bnot (bin sub (var \"v\") (lit 1))) (var \"x\")) (bin and (bin sub (var \"v\") (lit 1)) (var \"y\")))))"

#guard Go.stmtsToSexp lessOrEqAst =
  "((define \"x32\" (conv int32 (var \"x\"))) (define \"y32\" (conv int32 (var \"y\"))) (ret (conv int (bin and (bin shr (bin sub (bin sub (var \"x32\") (var \"y32\")) (lit 1)) (lit 31)) (lit 1)))))"

#guard Go.stmtsToSexp compareFn.body =
  "((ifreturn (bin ne (len (var \"x\")) (len (var \"y\"))) (conv int (lit 0))) (vardecl \"v\" byte) (forcount \"i\" (len (var \"x\")) ((compound or \"v\" (bin xor (index (var \"x\") (var \"i\")) (index (var \"y\") (var \"i\")))))) (callto (pvar \"%t0\") \"subtle.ConstantTimeByteEq\" ((var \"v\") (conv uint8 (lit 0)))) (ret (var \"%t0\")))"

#guard Go.stmtsToSexp copyAst =
  "((ifpanic (bin ne (len (var \"x\")) (len (var \"y\"))) \"subtle: slices have different lengths\") (define \"xmask\" (conv byte (bin sub (var \"v\") (lit 1)))) (define \"ymask\" (conv byte (bnot (bin sub (var \"v\") (lit 1))))) (forcount \"i\" (len (var \"x\")) ((assignidx (var \"x\") (var \"i\") (bin or (bin and (index (var \"x\") (var \"i\")) (var \"xmask\")) (bin and (index (var \"y\") (var \"i\")) (var \"ymask\")))))))"

/-! ## Constructors the six functions do not reach

  Hand-written too, so every constructor of `GoType`, `GoBinOp`, `GoExpr` and
  `GoStmt` is pinned, and not just the ones `subtle` happens to use. -/

open Go in
#guard (stmtsToSexp []) = "()"
open Go in
#guard (GoType.slice (.slice .uint8)).toSexp = "(slice (slice uint8))"
open Go in
#guard ([GoBinOp.xor, .and, .or, .andNot, .add, .sub, .mul, .shl, .shr,
         .eq, .ne, .lt, .le, .gt, .ge].map GoBinOp.toSexp)
  = ["xor", "and", "or", "andnot", "add", "sub", "mul", "shl", "shr",
     "eq", "ne", "lt", "le", "gt", "ge"]
open Go in
#guard ([GoType.byte, .uint8, .uint32, .uint64, .int32, .int64, .int].map GoType.toSexp)
  = ["byte", "uint8", "uint32", "uint64", "int32", "int64", "int"]
open Go in
#guard (GoExpr.neg (.lit 1)).toSexp = "(neg (lit 1))"
open Go in
#guard (GoExpr.min2 (.var "a") (.lit 2)).toSexp = "(min (var \"a\") (lit 2))"
open Go in
#guard (GoStmt.assign "x" (.lit 3)).toSexp = "(assign \"x\" (lit 3))"
open Go in
#guard GoStmt.retVoid.toSexp = "(retvoid)"
-- names and messages are JSON-quoted
open Go in
#guard (GoStmt.ifPanic (.lit 1) "a\"b\\c\nd").toSexp = "(ifpanic (lit 1) \"a\\\"b\\\\c\\nd\")"
-- a general `if` prints both branches, and a condition loop its body
open Go in
#guard (GoStmt.ifElse (.var "c") [.brk] []).toSexp = "(ifelse (var \"c\") ((break)) ())"
open Go in
#guard (GoStmt.forCond (.var "c") [.retVoid, .brk]).toSexp
  = "(forcond (var \"c\") ((retvoid) (break)))"
-- `append`, in both forms, and the n-way assignment and definition
open Go in
#guard (GoStmt.appendTo (.var "t") (.var "s") [.lit 1, .var "x"]).toSexp
  = "(appendto (pvar \"t\") (var \"s\") ((lit 1) (var \"x\")))"
open Go in
#guard (GoStmt.appendSpread (.var "t") (.var "s") (.var "u")).toSexp
  = "(appendspread (pvar \"t\") (var \"s\") (var \"u\"))"
open Go in
#guard (GoStmt.storeN [.var "a", .var "b"] [.var "b", .var "a"]).toSexp
  = "(storen ((pvar \"a\") (pvar \"b\")) ((var \"b\") (var \"a\")))"
open Go in
#guard (GoStmt.defineN ["a", "b"] [.var "b", .var "a"]).toSexp
  = "(definen (\"a\" \"b\") ((var \"b\") (var \"a\")))"
