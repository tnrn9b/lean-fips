import GoFips140Lean.Go.Syntax
import GoFips140Lean.Go.Surface

/-
  Go/Sexp.lean — s-expression printers for the Go fragment's syntax trees.

  ## The oracle format: the surface tree

  `Go.Surface.stmtsToSexp` prints the surface tree (`Go/Surface.lean`), the
  tree the grammar parses into. The format is shared with `tools/go-oracle`
  (`go-oracle asts`), which renders the SAME s-expressions from the normalized
  Go text using `go/parser`. `tools/oracle-check.sh asts` diffs the two, so a
  derived `<name>Surface` that differs from what Go's own parser sees in the
  fragment text fails CI.

  Names, operators and strings are JSON-quoted, numbers are decimal,
  separators are single spaces. Operators are Go's own spellings (`"^"`,
  `"&^"`, `"|="`). A conversion is a call, as go/parser reads it:

      type ::= (basic "n") | (named nil "n") | (named "pkg" "n")
             | (array N type) | (ptr type) | (slice type) | (generic type type)
             | (struct (("f" type) ...))
      expr ::= (lit N) | (ident "x") | (sel expr "f") | (call expr (expr ...))
             | (index expr expr) | (unop "op" expr) | (binop "op" expr expr)
             | (composite type-or-nil (elem ...)) | (addr expr) | (type type)
             | (deref expr) | (callspread expr (expr ...))
      elem ::= (nil expr) | (expr expr)
      stmt ::= (vardecl "x" type) | (varspec ("x" ...) type (expr ...))
             | (const "x" expr) | (varinit "x" expr) | (tconst "x" type expr)
             | (define ("x" ...) (expr ...))
             | (assign (expr ...) (expr ...)) | (compound "op=" expr expr)
             | (incdec expr "++") | (incdec expr "--") | (expr expr)
             | (ifreturn expr (expr ...)) | (ifpanic expr "msg")
             | (forcount "i" expr (stmt ...)) | (forfrom "i" N expr (stmt ...))
             | (ret (expr ...))
             | (ifthen expr (stmt ...)) | (ifelse expr (stmt ...) (stmt ...))
             | (forcond expr (stmt ...)) | (panic "msg")
             | (forthree (stmt ...) expr (stmt ...) (stmt ...))
             | (switch expr (clause ...))
    clause ::= (case (expr ...) (stmt ...)) | (default (stmt ...))

  The declaration trees (`SSig`, `STypeDecl`) print in the same style, for
  the `#sig` and `#types` lines of the oracle:

      sig   ::= (sig recv "name" (param ...) (type ...))
              | (sig recv "name" (param ...) () (param ...))
      recv  ::= nil | ("name" type)
      param ::= (("name" ...) type)
      decl  ::= (defn "name" type) | (alias "name" type)
      types ::= (decl ...)

  ## The evaluated tree

  `Go.stmtsToSexp` prints the evaluated tree (`Go/Syntax.lean`) in the format
  the oracle used before the grammar was retargeted. `Tests/Sexp.lean` still
  pins it; the oracle no longer compares it:

      type ::= byte | uint8 | uint16 | uint32 | uint64 | int8 | int32 | int64 | int | (slice type)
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

mutual

def GoType.toSexp : GoType → String
  | .byte => "byte"
  | .uint8 => "uint8"
  | .uint32 => "uint32"
  | .uint64 => "uint64"
  | .int8 => "int8"
  | .int32 => "int32"
  | .int64 => "int64"
  | .int => "int"
  | .slice t => "(slice " ++ t.toSexp ++ ")"
  | .array n t => "(array " ++ toString n ++ " " ++ t.toSexp ++ ")"
  | .strct fs => "(struct (" ++ GoType.fieldItems fs ++ "))"
  | .ptr t => "(ptr " ++ t.toSexp ++ ")"
  | .error => "error"
  | .bool => "bool"
  | .uint16 => "uint16"

/-- The fields of a struct type, each `(name type)`, separated by spaces. -/
def GoType.fieldItems : List (String × GoType) → String
  | [] => ""
  | [(f, t)] => "(" ++ sexpQuote f ++ " " ++ t.toSexp ++ ")"
  | (f, t) :: rest =>
      "(" ++ sexpQuote f ++ " " ++ t.toSexp ++ ") " ++ GoType.fieldItems rest

end

def Builtin.toSexp : Builtin → String
  | .mul64 => "mul64"
  | .add64 => "add64"
  | .sub64 => "sub64"

def GoBinOp.toSexp : GoBinOp → String
  | .xor => "xor"
  | .and => "and"
  | .or => "or"
  | .andNot => "andnot"
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "div"
  | .mod => "mod"
  | .shl => "shl"
  | .shr => "shr"
  | .eq => "eq"
  | .ne => "ne"
  | .lt => "lt"
  | .le => "le"
  | .gt => "gt"
  | .ge => "ge"

mutual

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
  | .addr p => "(addr " ++ p.toSexp ++ ")"
  | .load p => "(load " ++ p.toSexp ++ ")"
  | .newObj t => "(new " ++ t.toSexp ++ ")"
  | .strctLit fs => "(structlit (" ++ GoExpr.fieldItems fs ++ "))"
  | .global x => "(global " ++ sexpQuote x ++ ")"
  | .slice s lo hi =>
      "(slice " ++ s.toSexp ++ " " ++ lo.toSexp ++ " " ++ hi.toSexp ++ ")"
  | .cap s => "(cap " ++ s.toSexp ++ ")"
  | .makeSlice t k => "(make " ++ t.toSexp ++ " " ++ toString k ++ ")"
  | .errNew m => "(errnew " ++ sexpQuote m ++ ")"
  | .errNil => "(errnil)"
  | .convPtr t e => "(convptr " ++ t.toSexp ++ " " ++ e.toSexp ++ ")"
  | .sliceLit t es => "(slicelit " ++ t.toSexp ++ " (" ++ GoExpr.listItems es ++ "))"
  | .boolLit b => if b then "(boollit true)" else "(boollit false)"
  | .nilPtr => "(nilptr)"
  | .errOf t e => "(errof " ++ sexpQuote t ++ " " ++ e.toSexp ++ ")"

def GoPlace.toSexp : GoPlace → String
  | .var x => "(pvar " ++ sexpQuote x ++ ")"
  | .idx p i => "(pidx " ++ p.toSexp ++ " " ++ i.toSexp ++ ")"
  | .fld p f => "(pfld " ++ p.toSexp ++ " " ++ sexpQuote f ++ ")"
  | .deref e => "(deref " ++ e.toSexp ++ ")"
  | .sliceIdx s i => "(psidx " ++ s.toSexp ++ " " ++ i.toSexp ++ ")"

/-- The fields of a struct literal, each `("name" expr)`, separated by
    single spaces. -/
def GoExpr.fieldItems : List (String × GoExpr) → String
  | [] => ""
  | [(f, e)] => "(" ++ sexpQuote f ++ " " ++ e.toSexp ++ ")"
  | (f, e) :: rest => "(" ++ sexpQuote f ++ " " ++ e.toSexp ++ ") " ++ GoExpr.fieldItems rest

/-- A list of expressions, separated by single spaces. -/
def GoExpr.listItems : List GoExpr → String
  | [] => ""
  | [e] => e.toSexp
  | e :: rest => e.toSexp ++ " " ++ GoExpr.listItems rest

end

/-- An assignment target, `_` for a blank. -/
def optPlaceToSexp : Option GoPlace → String
  | none => "_"
  | some p => p.toSexp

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
  | .store p e => "(store " ++ p.toSexp ++ " " ++ e.toSexp ++ ")"
  | .tuple lhs b args =>
      "(tuple (" ++ " ".intercalate (lhs.map optPlaceToSexp) ++ ") " ++ b.toSexp
        ++ " (" ++ " ".intercalate (args.map GoExpr.toSexp) ++ "))"
  | .call f args =>
      "(callstmt " ++ sexpQuote f ++ " ("
        ++ " ".intercalate (args.map GoExpr.toSexp) ++ "))"
  | .callTo lhs f args =>
      "(callto " ++ optPlaceToSexp lhs ++ " " ++ sexpQuote f ++ " ("
        ++ " ".intercalate (args.map GoExpr.toSexp) ++ "))"
  | .brk => "(break)"
  | .brkIf c => "(breakif " ++ c.toSexp ++ ")"
  | .forRange i x e body =>
      "(forrange " ++ sexpQuote i ++ " "
        ++ (match x with | none => "_" | some y => sexpQuote y)
        ++ " " ++ e.toSexp ++ " (" ++ GoStmt.listItems body ++ "))"
  | .store2 p1 p2 e1 e2 =>
      "(store2 " ++ p1.toSexp ++ " " ++ p2.toSexp ++ " " ++ e1.toSexp ++ " "
        ++ e2.toSexp ++ ")"
  | .copyTo lhs d s =>
      "(copyto " ++ optPlaceToSexp lhs ++ " " ++ d.toSexp ++ " " ++ s.toSexp ++ ")"
  | .varDeclHeap x t => "(vardeclheap " ++ sexpQuote x ++ " " ++ t.toSexp ++ ")"
  | .ifElse c t e =>
      "(ifelse " ++ c.toSexp ++ " (" ++ GoStmt.listItems t ++ ") ("
        ++ GoStmt.listItems e ++ "))"
  | .forCond c body =>
      "(forcond " ++ c.toSexp ++ " (" ++ GoStmt.listItems body ++ "))"
  | .appendTo lhs s xs =>
      "(appendto " ++ lhs.toSexp ++ " " ++ s.toSexp ++ " ("
        ++ " ".intercalate (xs.map GoExpr.toSexp) ++ "))"
  | .appendSpread lhs s src =>
      "(appendspread " ++ lhs.toSexp ++ " " ++ s.toSexp ++ " " ++ src.toSexp ++ ")"
  | .storeN ps es =>
      "(storen (" ++ " ".intercalate (ps.map GoPlace.toSexp) ++ ") ("
        ++ " ".intercalate (es.map GoExpr.toSexp) ++ "))"
  | .defineN xs es =>
      "(definen (" ++ " ".intercalate (xs.map sexpQuote) ++ ") ("
        ++ " ".intercalate (es.map GoExpr.toSexp) ++ "))"

/-- The statements of a list, separated by single spaces, unparenthesised. -/
def GoStmt.listItems : List GoStmt → String
  | [] => ""
  | [s] => s.toSexp
  | s :: rest => s.toSexp ++ " " ++ GoStmt.listItems rest

end

/-- An evaluated statement list, parenthesised. Kept for the tests that pin
    the evaluated trees; the oracle compares the surface printer below. -/
def stmtsToSexp (ss : List GoStmt) : String :=
  "(" ++ GoStmt.listItems ss ++ ")"

end Go

/-! # The surface printer

  Prints the surface tree of `Go/Surface.lean` in the oracle format given in
  the header. This is what `lake exe print-asts` prints and what
  `tools/oracle-check.sh asts` compares with `go-oracle asts`. -/

namespace Go.Surface

open Go (sexpQuote)

/-- Items separated by single spaces, parenthesised. -/
def sexpList (items : List String) : String :=
  "(" ++ " ".intercalate items ++ ")"

mutual

def SType.toSexp : SType → String
  | .basic n => "(basic " ++ sexpQuote n ++ ")"
  | .named none n => "(named nil " ++ sexpQuote n ++ ")"
  | .named (some p) n => "(named " ++ sexpQuote p ++ " " ++ sexpQuote n ++ ")"
  | .array len t => "(array " ++ toString len ++ " " ++ t.toSexp ++ ")"
  | .ptr t => "(ptr " ++ t.toSexp ++ ")"
  | .slice t => "(slice " ++ t.toSexp ++ ")"
  | .generic t a => "(generic " ++ t.toSexp ++ " " ++ a.toSexp ++ ")"
  | .strct fs => "(struct (" ++ SType.fieldItems fs ++ "))"

/-- The fields of a struct type, each `("name" type)`, separated by single
    spaces, as `GoType.fieldItems` prints them. -/
def SType.fieldItems : List (String × SType) → String
  | [] => ""
  | [(f, t)] => "(" ++ sexpQuote f ++ " " ++ t.toSexp ++ ")"
  | (f, t) :: rest => "(" ++ sexpQuote f ++ " " ++ t.toSexp ++ ") " ++ SType.fieldItems rest

end

mutual

def SExpr.toSexp : SExpr → String
  | .lit n => "(lit " ++ toString n ++ ")"
  | .ident x => "(ident " ++ sexpQuote x ++ ")"
  | .sel x f => "(sel " ++ x.toSexp ++ " " ++ sexpQuote f ++ ")"
  | .call f args => "(call " ++ f.toSexp ++ " (" ++ SExpr.listItems args ++ "))"
  | .index s i => "(index " ++ s.toSexp ++ " " ++ i.toSexp ++ ")"
  | .unop op e => "(unop " ++ sexpQuote op ++ " " ++ e.toSexp ++ ")"
  | .binop op l r =>
      "(binop " ++ sexpQuote op ++ " " ++ l.toSexp ++ " " ++ r.toSexp ++ ")"
  | .composite t elems =>
      "(composite " ++ (match t with | none => "nil" | some t => t.toSexp)
        ++ " (" ++ SExpr.elemItems elems ++ "))"
  | .addrOf e => "(addr " ++ e.toSexp ++ ")"
  | .typeExpr t => "(type " ++ t.toSexp ++ ")"
  | .deref e => "(deref " ++ e.toSexp ++ ")"
  | .sliceExpr s lo hi =>
      "(sliceexpr " ++ s.toSexp ++ " " ++ SExpr.keyToSexp lo ++ " " ++ SExpr.keyToSexp hi ++ ")"
  | .rangeOf e => "(range " ++ e.toSexp ++ ")"
  | .str s => "(str " ++ sexpQuote s ++ ")"
  | .callSpread f args => "(callspread " ++ f.toSexp ++ " (" ++ SExpr.listItems args ++ "))"

/-- Expressions separated by single spaces, unparenthesised. -/
def SExpr.listItems : List SExpr → String
  | [] => ""
  | [e] => e.toSexp
  | e :: rest => e.toSexp ++ " " ++ SExpr.listItems rest

/-- Composite elements, each `(key value)`, separated by single spaces. -/
def SExpr.elemItems : List (Option SExpr × SExpr) → String
  | [] => ""
  | [e] => SExpr.elemToSexp e
  | e :: rest => SExpr.elemToSexp e ++ " " ++ SExpr.elemItems rest

/-- One composite element, `(key value)`. -/
def SExpr.elemToSexp : Option SExpr × SExpr → String
  | (k, v) => "(" ++ SExpr.keyToSexp k ++ " " ++ v.toSexp ++ ")"

/-- A composite key, `nil` when absent. -/
def SExpr.keyToSexp : Option SExpr → String
  | none => "nil"
  | some k => k.toSexp

end

mutual

def SStmt.toSexp : SStmt → String
  | .varDecl x t => "(vardecl " ++ sexpQuote x ++ " " ++ t.toSexp ++ ")"
  | .varSpec xs t vals =>
      "(varspec " ++ sexpList (xs.map sexpQuote) ++ " " ++ t.toSexp ++ " ("
        ++ SExpr.listItems vals ++ "))"
  | .constDecl x e => "(const " ++ sexpQuote x ++ " " ++ e.toSexp ++ ")"
  | .varInit x e => "(varinit " ++ sexpQuote x ++ " " ++ e.toSexp ++ ")"
  | .typedConst x t e =>
      "(tconst " ++ sexpQuote x ++ " " ++ t.toSexp ++ " " ++ e.toSexp ++ ")"
  | .define lhs rhs =>
      "(define " ++ sexpList (lhs.map sexpQuote) ++ " (" ++ SExpr.listItems rhs ++ "))"
  | .assign lhs rhs =>
      "(assign (" ++ SExpr.listItems lhs ++ ") (" ++ SExpr.listItems rhs ++ "))"
  | .compound op lhs rhs =>
      "(compound " ++ sexpQuote op ++ " " ++ lhs.toSexp ++ " " ++ rhs.toSexp ++ ")"
  | .incDec lhs inc =>
      "(incdec " ++ lhs.toSexp ++ " " ++ (if inc then "\"++\"" else "\"--\"") ++ ")"
  | .exprStmt e => "(expr " ++ e.toSexp ++ ")"
  | .ifReturn c es => "(ifreturn " ++ c.toSexp ++ " (" ++ SExpr.listItems es ++ "))"
  | .ifPanic c msg => "(ifpanic " ++ c.toSexp ++ " " ++ sexpQuote msg ++ ")"
  | .forCount i bound body =>
      "(forcount " ++ sexpQuote i ++ " " ++ bound.toSexp ++ " ("
        ++ SStmt.listItems body ++ "))"
  | .forFrom i k bound body =>
      "(forfrom " ++ sexpQuote i ++ " " ++ toString k ++ " " ++ bound.toSexp ++ " ("
        ++ SStmt.listItems body ++ "))"
  | .ret es => "(ret (" ++ SExpr.listItems es ++ "))"
  | .forRange k v e body =>
      "(forrange " ++ sexpQuote k ++ " " ++ (match v with | none => "nil" | some v => sexpQuote v)
        ++ " " ++ e.toSexp ++ " (" ++ SStmt.listItems body ++ "))"
  | .brk l => "(break " ++ (match l with | none => "nil" | some l => sexpQuote l) ++ ")"
  | .cont l => "(continue " ++ (match l with | none => "nil" | some l => sexpQuote l) ++ ")"
  | .ifThen c body => "(ifthen " ++ c.toSexp ++ " (" ++ SStmt.listItems body ++ "))"
  | .ifElse c t e =>
      "(ifelse " ++ c.toSexp ++ " (" ++ SStmt.listItems t ++ ") (" ++ SStmt.listItems e ++ "))"
  | .forCond c body => "(forcond " ++ c.toSexp ++ " (" ++ SStmt.listItems body ++ "))"
  | .forThree i c p body =>
      "(forthree (" ++ SStmt.listItems i ++ ") " ++ c.toSexp ++ " (" ++ SStmt.listItems p
        ++ ") (" ++ SStmt.listItems body ++ "))"
  | .switch tag body => "(switch " ++ tag.toSexp ++ " (" ++ SStmt.listItems body ++ "))"
  | .caseOf es body =>
      "(case (" ++ SExpr.listItems es ++ ") (" ++ SStmt.listItems body ++ "))"
  | .dflt body => "(default (" ++ SStmt.listItems body ++ "))"
  | .panic m => "(panic " ++ sexpQuote m ++ ")"

/-- The statements of a list, separated by single spaces, unparenthesised. -/
def SStmt.listItems : List SStmt → String
  | [] => ""
  | [s] => s.toSexp
  | s :: rest => s.toSexp ++ " " ++ SStmt.listItems rest

end

/-- A surface statement list, parenthesised: the `line` payload of the oracle
    format. -/
def stmtsToSexp (ss : List SStmt) : String :=
  "(" ++ SStmt.listItems ss ++ ")"

/-- One parameter group, `(("name" ...) type)`. -/
def SParam.toSexp (p : SParam) : String :=
  "(" ++ sexpList (p.names.map sexpQuote) ++ " " ++ p.ty.toSexp ++ ")"

/-- The parameter groups of a variadic head: the last group's type, held as
    `[]T`, prints as `(variadic T)`. A last group whose type is not a slice
    cannot come from the grammar; it prints as `(variadic ?)`, which
    go-oracle never prints. -/
def SParam.variadicSexps : List SParam → List String
  | [] => []
  | [p] =>
      match p.ty with
      | .slice t => ["(" ++ sexpList (p.names.map sexpQuote) ++ " (variadic " ++ t.toSexp ++ "))"]
      | _ => ["(" ++ sexpList (p.names.map sexpQuote) ++ " (variadic ?))"]
  | p :: ps => p.toSexp :: SParam.variadicSexps ps

/-- A signature, `(sig recv "name" (param ...) (type ...))`, the receiver
    `("name" type)` or `nil`: the `line` payload of a `#sig` line. A head
    with named results carries them as a sixth item, in the parameters'
    format: `(sig recv "name" (param ...) () (param ...))`. In a variadic
    head (`SSig.variadic`) the last group's type, held as `[]T`, prints as
    `(variadic T)`, as go-oracle prints Go's `...T`. -/
def SSig.toSexp (s : SSig) : String :=
  let recv := match s.recv with
    | none => "nil"
    | some (n, t) => "(" ++ sexpQuote n ++ " " ++ t.toSexp ++ ")"
  let named := match s.namedResults with
    | [] => ""
    | ps => " " ++ sexpList (ps.map SParam.toSexp)
  let params := if s.variadic then SParam.variadicSexps s.params else s.params.map SParam.toSexp
  "(sig " ++ recv ++ " " ++ sexpQuote s.name ++ " " ++ sexpList params
    ++ " " ++ sexpList (s.results.map SType.toSexp) ++ named ++ ")"

/-- A type declaration, `(defn "name" type)` or `(alias "name" type)`. -/
def STypeDecl.toSexp : STypeDecl → String
  | .defn n t => "(defn " ++ sexpQuote n ++ " " ++ t.toSexp ++ ")"
  | .alias n t => "(alias " ++ sexpQuote n ++ " " ++ t.toSexp ++ ")"

/-- A package's type declarations, parenthesised: the `line` payload of a
    `#types` line. -/
def typeDeclsToSexp (ds : List STypeDecl) : String :=
  sexpList (ds.map STypeDecl.toSexp)

end Go.Surface
