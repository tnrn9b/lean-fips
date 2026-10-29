// Command go-oracle is a test and CI oracle: Go's own parser reporting where
// every function body is, to be compared byte-for-byte with the normalizer's
// scanner (tools/goscan.py). It never produces a derived definition.
//
//	go-oracle bodies FILE...
//
// prints one line for every top-level function WITH A BODY in each FILE,
// files sorted by name (bytewise), functions by `func` offset:
//
//		<file>\t<func_offset>\t<recv>\t<name>\t<body_start>\t<body_end>
//
//	  - <file> is the argument exactly as given.
//	  - Every offset is a UTF-8 BYTE offset from the start of the file (what
//	    go/token reports), never a code-point index.
//	  - <func_offset> is the offset of the `func` keyword.
//	  - <body_start> is the offset just past the body's `{`; <body_end> is the
//	    offset of the matching `}`. The body is src[body_start:body_end].
//	  - <recv> is the receiver's base type name with `*`, parentheses and type
//	    arguments removed (`Point` for `(p *Point[P])`), or `-` for a plain
//	    function.
//	  - Bodyless declarations (assembly-backed, //go:linkname stubs) print
//	    nothing.
//
// This is exactly what tools/goscan.py's find_functions yields as
// FuncDecl(func_offset, recv, name, body_start, body_end).
//
// Refuse loudly: a file that does not parse, or a receiver this program does
// not understand, exits 1 naming the file; nothing is skipped.
//
//	go-oracle asts FRAGMENTS.json
//
// reads the JSON array `tools/normalize-go.py --fragments` prints
// ({"name", "signature", "fragment"}), parses each as
// `package p; func F<signature> { <fragment> }` with go/parser, and prints
// one line per entry, in input order, in the s-expression format of
// GoFips140Lean/Go/Sexp.lean:
//
//	<name>\t(<stmt> ...)
//
// Anything outside the mapping table (see `astStmt` and `astExpr`) exits 1
// naming the construct and its position in the synthesized source.
package main

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"math/big"
	"os"
	"sort"
	"strconv"
	"strings"
)

func main() {
	if len(os.Args) == 3 && os.Args[1] == "asts" {
		asts(os.Args[2])
		return
	}
	if len(os.Args) < 3 || os.Args[1] != "bodies" {
		fmt.Fprintln(os.Stderr, "usage: go-oracle bodies FILE...\n       go-oracle asts FRAGMENTS.json")
		os.Exit(2)
	}
	files := append([]string(nil), os.Args[2:]...)
	sort.Strings(files)
	for i := 1; i < len(files); i++ {
		if files[i] == files[i-1] {
			fail("%s: given more than once", files[i])
		}
	}
	for _, name := range files {
		bodies(name)
	}
}

func fail(format string, args ...any) {
	fmt.Fprintf(os.Stderr, "go-oracle: "+format+"\n", args...)
	os.Exit(1)
}

func bodies(name string) {
	src, err := os.ReadFile(name)
	if err != nil {
		fail("%v", err)
	}
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, name, src, parser.ParseComments)
	if err != nil {
		fail("%s: %v", name, err)
	}
	for _, d := range f.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || fn.Body == nil {
			continue
		}
		recv := "-"
		if fn.Recv != nil {
			if len(fn.Recv.List) != 1 {
				fail("%s: func %s at byte offset %d: %d receivers", name, fn.Name.Name,
					fset.Position(fn.Pos()).Offset, len(fn.Recv.List))
			}
			recv = baseType(name, fset, fn, fn.Recv.List[0].Type)
		}
		fmt.Printf("%s\t%d\t%s\t%s\t%d\t%d\n", name,
			fset.Position(fn.Type.Func).Offset, recv, fn.Name.Name,
			fset.Position(fn.Body.Lbrace).Offset+1, fset.Position(fn.Body.Rbrace).Offset)
	}
}

// baseType strips `*`, parentheses and type arguments from a receiver type.
func baseType(name string, fset *token.FileSet, fn *ast.FuncDecl, e ast.Expr) string {
	for {
		switch t := e.(type) {
		case *ast.StarExpr:
			e = t.X
		case *ast.ParenExpr:
			e = t.X
		case *ast.IndexExpr:
			e = t.X
		case *ast.IndexListExpr:
			e = t.X
		case *ast.Ident:
			return t.Name
		default:
			fail("%s: func %s at byte offset %d: unrecognised receiver type %T", name,
				fn.Name.Name, fset.Position(fn.Pos()).Offset, e)
		}
	}
}

// ---------------------------------------------------------------------------
// asts

// fragmentEntry is one element of `normalize-go.py --fragments`.
type fragmentEntry struct {
	Name      string `json:"name"`
	Signature string `json:"signature"`
	Fragment  string `json:"fragment"`
}

func asts(path string) {
	data, err := os.ReadFile(path)
	if err != nil {
		fail("%v", err)
	}
	dec := json.NewDecoder(strings.NewReader(string(data)))
	dec.DisallowUnknownFields()
	var entries []fragmentEntry
	if err := dec.Decode(&entries); err != nil {
		fail("asts: %s: %v", path, err)
	}
	if len(entries) == 0 {
		fail("asts: %s: no fragments", path)
	}
	for _, e := range entries {
		fmt.Printf("%s\t%s\n", e.Name, astLine(e))
	}
}

// astLine parses `package p; func F<signature> { <fragment> }` and renders the
// body's statements. Anything it does not understand exits 1.
func astLine(e fragmentEntry) string {
	src := "package p\nfunc F" + e.Signature + " {\n" + e.Fragment + "\n}\n"
	fset := token.NewFileSet()
	file := e.Name + ".go"
	f, err := parser.ParseFile(fset, file, src, 0)
	if err != nil {
		fail("asts: %s: does not parse: %v", e.Name, err)
	}
	if len(f.Decls) != 1 {
		fail("asts: %s: want exactly one declaration, got %d", e.Name, len(f.Decls))
	}
	fn, ok := f.Decls[0].(*ast.FuncDecl)
	if !ok || fn.Recv != nil || fn.Name.Name != "F" || fn.Body == nil {
		fail("asts: %s: the signature does not make a plain function F", e.Name)
	}
	c := &converter{fset: fset, fn: e.Name}
	return c.stmts(fn.Body.List)
}

type converter struct {
	fset *token.FileSet
	fn   string
}

func (c *converter) refuse(n ast.Node, what string) {
	fail("asts: %s: unsupported %s at %s", c.fn, what, c.fset.Position(n.Pos()))
}

// quote matches sexpQuote in GoFips140Lean/Go/Sexp.lean exactly.
func quote(s string) string {
	var b strings.Builder
	b.WriteByte('"')
	for _, r := range s {
		switch {
		case r == '"':
			b.WriteString(`\"`)
		case r == '\\':
			b.WriteString(`\\`)
		case r == '\n':
			b.WriteString(`\n`)
		case r == '\t':
			b.WriteString(`\t`)
		case r == '\r':
			b.WriteString(`\r`)
		case r < 0x20:
			fmt.Fprintf(&b, `\u00%02x`, r)
		default:
			b.WriteRune(r)
		}
	}
	b.WriteByte('"')
	return b.String()
}

var baseTypes = map[string]bool{
	"byte": true, "uint8": true, "uint32": true, "uint64": true,
	"int32": true, "int64": true, "int": true,
}

var binOps = map[token.Token]string{
	token.XOR: "xor", token.AND: "and", token.OR: "or", token.AND_NOT: "andnot",
	token.ADD: "add", token.SUB: "sub", token.MUL: "mul",
	token.SHL: "shl", token.SHR: "shr",
	token.EQL: "eq", token.NEQ: "ne", token.LSS: "lt", token.LEQ: "le",
	token.GTR: "gt", token.GEQ: "ge",
}

var compoundOps = map[token.Token]string{
	token.OR_ASSIGN: "or", token.XOR_ASSIGN: "xor", token.AND_ASSIGN: "and",
	token.AND_NOT_ASSIGN: "andnot", token.ADD_ASSIGN: "add", token.SUB_ASSIGN: "sub",
	token.MUL_ASSIGN: "mul", token.SHL_ASSIGN: "shl", token.SHR_ASSIGN: "shr",
}

func (c *converter) stmts(list []ast.Stmt) string {
	parts := make([]string, 0, len(list))
	for _, s := range list {
		parts = append(parts, c.stmt(s))
	}
	return "(" + strings.Join(parts, " ") + ")"
}

func (c *converter) typ(e ast.Expr) string {
	if id, ok := e.(*ast.Ident); ok && baseTypes[id.Name] {
		return id.Name
	}
	c.refuse(e, fmt.Sprintf("type %T (want one of the seven types)", e))
	return ""
}

func (c *converter) ident(e ast.Expr, what string) string {
	id, ok := e.(*ast.Ident)
	if !ok {
		c.refuse(e, fmt.Sprintf("%s %T (want an identifier)", what, e))
	}
	return id.Name
}

func (c *converter) stmt(s ast.Stmt) string {
	switch s := s.(type) {
	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR || len(gd.Specs) != 1 {
			c.refuse(s, "declaration (want one `var x T`)")
		}
		vs := gd.Specs[0].(*ast.ValueSpec)
		if len(vs.Names) != 1 || len(vs.Values) != 0 || vs.Type == nil {
			c.refuse(vs, "var declaration (want `var x T`)")
		}
		return "(vardecl " + quote(vs.Names[0].Name) + " " + c.typ(vs.Type) + ")"
	case *ast.AssignStmt:
		if len(s.Lhs) != 1 || len(s.Rhs) != 1 {
			c.refuse(s, "multi-value assignment")
		}
		rhs := c.expr(s.Rhs[0])
		switch s.Tok {
		case token.DEFINE:
			return "(define " + quote(c.ident(s.Lhs[0], "define target")) + " " + rhs + ")"
		case token.ASSIGN:
			if ix, ok := s.Lhs[0].(*ast.IndexExpr); ok {
				return "(assignidx " + c.expr(ix.X) + " " + c.expr(ix.Index) + " " + rhs + ")"
			}
			return "(assign " + quote(c.ident(s.Lhs[0], "assignment target")) + " " + rhs + ")"
		default:
			op, ok := compoundOps[s.Tok]
			if !ok {
				c.refuse(s, "assignment operator "+s.Tok.String())
			}
			return "(compound " + op + " " + quote(c.ident(s.Lhs[0], "compound target")) + " " + rhs + ")"
		}
	case *ast.IfStmt:
		if s.Init != nil || s.Else != nil {
			c.refuse(s, "if with an init or an else")
		}
		if len(s.Body.List) != 1 {
			c.refuse(s, "if body (want exactly one statement)")
		}
		cond := c.expr(s.Cond)
		switch b := s.Body.List[0].(type) {
		case *ast.ReturnStmt:
			if len(b.Results) != 1 {
				c.refuse(b, "return in an if (want one result)")
			}
			return "(ifreturn " + cond + " " + c.expr(b.Results[0]) + ")"
		case *ast.ExprStmt:
			call, ok := b.X.(*ast.CallExpr)
			if ok {
				if id, isId := call.Fun.(*ast.Ident); isId && id.Name == "panic" &&
					len(call.Args) == 1 && !call.Ellipsis.IsValid() {
					if lit, isLit := call.Args[0].(*ast.BasicLit); isLit && lit.Kind == token.STRING {
						msg, err := strconv.Unquote(lit.Value)
						if err != nil {
							c.refuse(lit, "string literal: "+err.Error())
						}
						return "(ifpanic " + cond + " " + quote(msg) + ")"
					}
				}
			}
			c.refuse(b, "statement in an if (want return or panic(\"msg\"))")
		default:
			c.refuse(b, fmt.Sprintf("statement %T in an if", b))
		}
	case *ast.ForStmt:
		init, ok := s.Init.(*ast.AssignStmt)
		if !ok || init.Tok != token.DEFINE || len(init.Lhs) != 1 || len(init.Rhs) != 1 {
			c.refuse(s, "for (want `for i := 0; i < b; i++`)")
		}
		i := c.ident(init.Lhs[0], "loop variable")
		zero, ok := init.Rhs[0].(*ast.BasicLit)
		if !ok || zero.Kind != token.INT || c.intValue(zero).Sign() != 0 {
			c.refuse(init, "for init (want `i := 0`)")
		}
		cond, ok := s.Cond.(*ast.BinaryExpr)
		if !ok || cond.Op != token.LSS || c.ident(cond.X, "loop condition") != i {
			c.refuse(s, "for condition (want `i < bound`)")
		}
		post, ok := s.Post.(*ast.IncDecStmt)
		if !ok || post.Tok != token.INC || c.ident(post.X, "loop increment") != i {
			c.refuse(s, "for post statement (want `i++`)")
		}
		return "(forcount " + quote(i) + " " + c.expr(cond.Y) + " " + c.stmts(s.Body.List) + ")"
	case *ast.ReturnStmt:
		switch len(s.Results) {
		case 0:
			return "(retvoid)"
		case 1:
			return "(ret " + c.expr(s.Results[0]) + ")"
		}
		c.refuse(s, "return of several values")
	}
	c.refuse(s, fmt.Sprintf("statement %T", s))
	return ""
}

func (c *converter) intValue(lit *ast.BasicLit) *big.Int {
	n, ok := new(big.Int).SetString(lit.Value, 0)
	if !ok {
		c.refuse(lit, "integer literal "+lit.Value)
	}
	return n
}

func (c *converter) expr(e ast.Expr) string {
	switch e := e.(type) {
	case *ast.ParenExpr:
		return c.expr(e.X)
	case *ast.Ident:
		return "(var " + quote(e.Name) + ")"
	case *ast.BasicLit:
		if e.Kind != token.INT {
			c.refuse(e, "literal "+e.Kind.String()+" "+e.Value)
		}
		return "(lit " + c.intValue(e).String() + ")"
	case *ast.UnaryExpr:
		switch e.Op {
		case token.XOR:
			return "(bnot " + c.expr(e.X) + ")"
		case token.SUB:
			return "(neg " + c.expr(e.X) + ")"
		}
		c.refuse(e, "unary operator "+e.Op.String())
	case *ast.BinaryExpr:
		op, ok := binOps[e.Op]
		if !ok {
			c.refuse(e, "binary operator "+e.Op.String())
		}
		return "(bin " + op + " " + c.expr(e.X) + " " + c.expr(e.Y) + ")"
	case *ast.CallExpr:
		id, ok := e.Fun.(*ast.Ident)
		if !ok || e.Ellipsis.IsValid() {
			c.refuse(e, fmt.Sprintf("call of %T", e.Fun))
		}
		switch {
		case baseTypes[id.Name] && len(e.Args) == 1:
			return "(conv " + id.Name + " " + c.expr(e.Args[0]) + ")"
		case id.Name == "len" && len(e.Args) == 1:
			return "(len " + c.expr(e.Args[0]) + ")"
		case id.Name == "min" && len(e.Args) == 2:
			return "(min " + c.expr(e.Args[0]) + " " + c.expr(e.Args[1]) + ")"
		}
		c.refuse(e, fmt.Sprintf("call %s with %d arguments", id.Name, len(e.Args)))
	case *ast.IndexExpr:
		return "(index " + c.expr(e.X) + " " + c.expr(e.Index) + ")"
	}
	c.refuse(e, fmt.Sprintf("expression %T", e))
	return ""
}
