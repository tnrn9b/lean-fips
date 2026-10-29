import GoFips140Lean.Go.Syntax

/-
  Go/Sexp.lean — an s-expression printer for the Go fragment's syntax trees.

  The format is shared with `tools/go-oracle` (`go-oracle asts`), which renders
  the SAME s-expressions from the normalized Go text using `go/parser`.
  `tools/oracle-check.sh asts` diffs the two, so a derived `<name>Ast` that
  differs from what Go's own parser sees in the fragment text fails CI.

  Names and strings are JSON-quoted, numbers are decimal, separators are single
  spaces:

      type ::= byte | uint8 | uint32 | uint64 | int32 | int64 | int | (slice type)
      op   ::= xor | and | or | andnot | add | sub | mul | shl | shr
             | eq | ne | lt | le | gt | ge
      expr ::= (lit N) | (var "x") | (bnot e) | (neg e) | (bin op e e)
             | (conv type e) | (index e e) | (len e) | (min e e)
      stmt ::= (vardecl "x" type) | (define "x" e) | (assign "x" e)
             | (assignidx e e e) | (compound op "x" e) | (ifreturn e e)
             | (ifpanic e "msg") | (forcount "i" e (stmt ...)) | (ret e)
             | (retvoid)

  The quoting is the one `go-oracle` implements: `"` and `\` are backslash
  escaped, newline, tab and carriage return are `\n`, `\t`, `\r`, every other
  code point below 0x20 is `\u00XX` in lower case, and everything else is
  emitted as is.

  Printing only: no theorems here, and nothing in this file is used by the
  derivation. Constructor names are those of Go/Syntax.lean.
-/

namespace Go

/-- A quoted name or message. See the header for the escapes. -/
def sexpQuote (s : String) : String :=
  let hex (n : Nat) : Char := (Nat.toDigits 16 n).head!
  let esc (c : Char) : String :=
    if c == '"' then "\\\""
    else if c == '\\' then "\\\\"
    else if c == '\n' then "\\n"
    else if c == '\t' then "\\t"
    else if c == '\r' then "\\r"
    else if c.toNat < 0x20 then
      "\\u00" ++ String.singleton (hex (c.toNat / 16)) ++ String.singleton (hex (c.toNat % 16))
    else String.singleton c
  "\"" ++ String.join (s.toList.map esc) ++ "\""

def GoType.toSexp : GoType → String
  | .byte => "byte"
  | .uint8 => "uint8"
  | .uint32 => "uint32"
  | .uint64 => "uint64"
  | .int32 => "int32"
  | .int64 => "int64"
  | .int => "int"
  | .slice t => "(slice " ++ t.toSexp ++ ")"

def GoBinOp.toSexp : GoBinOp → String
  | .xor => "xor"
  | .and => "and"
  | .or => "or"
  | .andNot => "andnot"
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .shl => "shl"
  | .shr => "shr"
  | .eq => "eq"
  | .ne => "ne"
  | .lt => "lt"
  | .le => "le"
  | .gt => "gt"
  | .ge => "ge"

def GoExpr.toSexp : GoExpr → String
  | .lit n => "(lit " ++ toString n ++ ")"
  | .var x => "(var " ++ sexpQuote x ++ ")"
  | .bnot e => "(bnot " ++ e.toSexp ++ ")"
  | .neg e => "(neg " ++ e.toSexp ++ ")"
  | .bin op l r => "(bin " ++ op.toSexp ++ " " ++ l.toSexp ++ " " ++ r.toSexp ++ ")"
  | .conv t e => "(conv " ++ t.toSexp ++ " " ++ e.toSexp ++ ")"
  | .index s i => "(index " ++ s.toSexp ++ " " ++ i.toSexp ++ ")"
  | .len s => "(len " ++ s.toSexp ++ ")"
  | .min2 a b => "(min " ++ a.toSexp ++ " " ++ b.toSexp ++ ")"

mutual

def GoStmt.toSexp : GoStmt → String
  | .varDecl x t => "(vardecl " ++ sexpQuote x ++ " " ++ t.toSexp ++ ")"
  | .define x e => "(define " ++ sexpQuote x ++ " " ++ e.toSexp ++ ")"
  | .assign x e => "(assign " ++ sexpQuote x ++ " " ++ e.toSexp ++ ")"
  | .assignIdx s i e =>
      "(assignidx " ++ s.toSexp ++ " " ++ i.toSexp ++ " " ++ e.toSexp ++ ")"
  | .compound op x e =>
      "(compound " ++ op.toSexp ++ " " ++ sexpQuote x ++ " " ++ e.toSexp ++ ")"
  | .ifReturn c e => "(ifreturn " ++ c.toSexp ++ " " ++ e.toSexp ++ ")"
  | .ifPanic c msg => "(ifpanic " ++ c.toSexp ++ " " ++ sexpQuote msg ++ ")"
  | .forCount i bound body =>
      "(forcount " ++ sexpQuote i ++ " " ++ bound.toSexp ++ " ("
        ++ GoStmt.listItems body ++ "))"
  | .ret e => "(ret " ++ e.toSexp ++ ")"
  | .retVoid => "(retvoid)"

/-- The statements of a list, separated by single spaces, unparenthesised. -/
def GoStmt.listItems : List GoStmt → String
  | [] => ""
  | [s] => s.toSexp
  | s :: rest => s.toSexp ++ " " ++ GoStmt.listItems rest

end

/-- A statement list, parenthesised: the `line` payload of the oracle format. -/
def stmtsToSexp (ss : List GoStmt) : String :=
  "(" ++ GoStmt.listItems ss ++ ")"

end Go
