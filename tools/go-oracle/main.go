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
// ({"name", "signature", "fragment", and the fields "original" and
// "rewrites", which this mode ignores}), parses each as
// `package p; func F<signature> { <fragment> }` with go/parser, and prints
// one line per entry, in input order, in the surface s-expression format of
// GoFips140Lean/Go/Sexp.lean (`Go.Surface.stmtsToSexp`):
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
	// Original and Rewrites are read by tools/oracle-check.sh, which renders
	// the original body through this same mode; astLine uses neither.
	Original string   `json:"original,omitempty"`
	Rewrites []string `json:"rewrites,omitempty"`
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

// The type names printed as (basic "n"): `bool` and the thirteen integer
// type names, as Go.Surface.basicTypeNames in
// GoFips140Lean/Go/StmtBuilders.lean lists them. Any other name is
// (named nil "n"). `byte` and `rune` are printed as written, not as the
// `uint8` and `int32` they alias.
var baseTypes = map[string]bool{
	"bool": true, "byte": true, "rune": true,
	"uint8": true, "uint16": true, "uint32": true, "uint64": true, "uint": true, "uintptr": true,
	"int8": true, "int16": true, "int32": true, "int64": true, "int": true,
}

// The operators today's grammar parses, printed as Go spells them
// (token.Token.String), which is also how the Lean surface tree carries them.
// That is every binary operator Go has, at all five levels.
var binOps = map[token.Token]bool{
	token.LOR: true, token.LAND: true,
	token.XOR: true, token.AND: true, token.OR: true, token.AND_NOT: true,
	token.ADD: true, token.SUB: true, token.MUL: true, token.QUO: true, token.REM: true,
	token.SHL: true, token.SHR: true,
	token.EQL: true, token.NEQ: true, token.LSS: true, token.LEQ: true,
	token.GTR: true, token.GEQ: true,
}

// The unary operators printed as (unop "op" x). Unary `&` is (addr x),
// handled on its own.
var unOps = map[token.Token]bool{
	token.XOR: true, token.SUB: true, token.NOT: true,
}

var compoundOps = map[token.Token]bool{
	token.OR_ASSIGN: true, token.XOR_ASSIGN: true, token.AND_ASSIGN: true,
	token.AND_NOT_ASSIGN: true, token.ADD_ASSIGN: true, token.SUB_ASSIGN: true,
	token.MUL_ASSIGN: true, token.SHL_ASSIGN: true, token.SHR_ASSIGN: true,
}

func (c *converter) stmts(list []ast.Stmt) string {
	parts := make([]string, 0, len(list))
	for _, s := range list {
		parts = append(parts, c.stmt(s))
	}
	return "(" + strings.Join(parts, " ") + ")"
}

// exprs renders a parenthesised, space-separated expression list.
func (c *converter) exprs(list []ast.Expr) string {
	parts := make([]string, 0, len(list))
	for _, e := range list {
		parts = append(parts, c.expr(e))
	}
	return "(" + strings.Join(parts, " ") + ")"
}

// typ renders a type: a `var` declaration's type, a composite literal's
// type, or an element type within one. As Go.Surface.TypeOf in
// GoFips140Lean/Go/StmtBuilders.lean reads them:
//
//   - an identifier in baseTypes is (basic "n"), any other is (named nil "n");
//   - `pkg.T`, a selector of an identifier, is (named "pkg" "T");
//   - `[N]T` with N an integer literal is (array N type), `[]T` is
//     (slice type), and `*T` is (ptr type);
//   - `T[A]`, a generic type instantiated with one type argument, is
//     (generic type type).
//
// Anything else is refused: `[...]T`, an array length that is not an integer
// literal (Go.Surface.SType.array holds a number), a parenthesized type, a
// generic type with several type arguments, and map, struct, function,
// channel and interface types.
func (c *converter) typ(e ast.Expr) string {
	switch t := e.(type) {
	case *ast.Ident:
		if t.Name == "_" {
			c.refuse(t, "the blank identifier as a type")
		}
		if baseTypes[t.Name] {
			return "(basic " + quote(t.Name) + ")"
		}
		return "(named nil " + quote(t.Name) + ")"
	case *ast.SelectorExpr:
		pkg, ok := t.X.(*ast.Ident)
		if !ok {
			c.refuse(t, fmt.Sprintf("qualified type %T (want pkg.T)", t.X))
		}
		return "(named " + quote(pkg.Name) + " " + quote(t.Sel.Name) + ")"
	case *ast.ArrayType:
		if t.Len == nil {
			return "(slice " + c.typ(t.Elt) + ")"
		}
		lit, ok := t.Len.(*ast.BasicLit)
		if !ok || lit.Kind != token.INT {
			c.refuse(t, fmt.Sprintf("array length %T (want an integer literal)", t.Len))
		}
		return "(array " + c.intValue(lit).String() + " " + c.typ(t.Elt) + ")"
	case *ast.StarExpr:
		return "(ptr " + c.typ(t.X) + ")"
	case *ast.IndexExpr:
		return "(generic " + c.typ(t.X) + " " + c.typ(t.Index) + ")"
	}
	c.refuse(e, fmt.Sprintf("type %T", e))
	return ""
}

// elems renders a composite literal's elements, each (key value) with the
// key nil for a positional element, as Go.Surface.SExpr.elemToSexp prints
// them. A key is any expression, including an elided literal.
func (c *converter) elems(list []ast.Expr) string {
	parts := make([]string, 0, len(list))
	for _, el := range list {
		if kv, ok := el.(*ast.KeyValueExpr); ok {
			parts = append(parts, "("+c.expr(kv.Key)+" "+c.expr(kv.Value)+")")
			continue
		}
		parts = append(parts, "(nil "+c.expr(el)+")")
	}
	return "(" + strings.Join(parts, " ") + ")"
}

func (c *converter) ident(e ast.Expr, what string) string {
	id, ok := e.(*ast.Ident)
	if !ok {
		c.refuse(e, fmt.Sprintf("%s %T (want an identifier)", what, e))
	}
	return id.Name
}

// name is ident for a name that DECLARES something other than an assignment
// target (a `var` name, a loop counter): `_` is refused there, as `Go.lower`
// refuses it. The blank identifier is representable only as an assignment
// or define target.
func (c *converter) name(e ast.Expr, what string) string {
	n := c.ident(e, what)
	if n == "_" {
		c.refuse(e, "the blank identifier as a "+what)
	}
	return n
}

// targets renders an assignment's left-hand side: expressions, except that
// the blank identifier `_` is allowed there and prints as (ident "_"), the
// one place an expression list may hold it.
func (c *converter) targets(list []ast.Expr) string {
	parts := make([]string, 0, len(list))
	for _, e := range list {
		if id, ok := e.(*ast.Ident); ok && id.Name == "_" {
			parts = append(parts, "(ident "+quote(id.Name)+")")
			continue
		}
		parts = append(parts, c.expr(e))
	}
	return "(" + strings.Join(parts, " ") + ")"
}

func (c *converter) stmt(s ast.Stmt) string {
	switch s := s.(type) {
	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR || len(gd.Specs) != 1 {
			c.refuse(s, "declaration (want one `var x T`)")
		}
		vs := gd.Specs[0].(*ast.ValueSpec)
		if vs.Type == nil {
			c.refuse(vs, "var declaration (want a type: `var x T`, `var a, b T` or `var x T = e`)")
		}
		// `var x T` is (vardecl ...); several names or any value is
		// (varspec ...), as Go.Surface.mkVarDecl and mkVarInit build them.
		if len(vs.Names) == 1 && len(vs.Values) == 0 {
			return "(vardecl " + quote(c.name(vs.Names[0], "var name")) + " " + c.typ(vs.Type) + ")"
		}
		names := make([]string, 0, len(vs.Names))
		for _, n := range vs.Names {
			names = append(names, quote(c.name(n, "var name")))
		}
		return "(varspec (" + strings.Join(names, " ") + ") " + c.typ(vs.Type) + " " +
			c.exprs(vs.Values) + ")"
	case *ast.AssignStmt:
		// `=` and `:=` take any number of targets and values, as go/parser
		// reads them (the counts are the type checker's business, and
		// Go.lower's). A compound assignment has one of each.
		switch s.Tok {
		case token.DEFINE:
			names := make([]string, 0, len(s.Lhs))
			named := false
			for _, l := range s.Lhs {
				n := c.ident(l, "define target")
				if n != "_" {
					named = true
				}
				names = append(names, quote(n))
			}
			// `_ := e` and `_, _ := f()` declare nothing; go/parser accepts
			// them and the type checker refuses them ("no new variables on
			// left side of :="). The grammar refuses them too (spec Amendment 15).
			if !named {
				c.refuse(s, "define with no name other than the blank identifier")
			}
			return "(define (" + strings.Join(names, " ") + ") " + c.exprs(s.Rhs) + ")"
		case token.ASSIGN:
			return "(assign " + c.targets(s.Lhs) + " " + c.exprs(s.Rhs) + ")"
		default:
			if !compoundOps[s.Tok] {
				c.refuse(s, "assignment operator "+s.Tok.String())
			}
			if len(s.Lhs) != 1 || len(s.Rhs) != 1 {
				c.refuse(s, "compound assignment (want one target and one value)")
			}
			return "(compound " + quote(s.Tok.String()) + " " + c.expr(s.Lhs[0]) + " " +
				c.expr(s.Rhs[0]) + ")"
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
			if len(b.Results) == 0 {
				c.refuse(b, "return in an if (want at least one result)")
			}
			return "(ifreturn " + cond + " " + c.exprs(b.Results) + ")"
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
		i := c.name(init.Lhs[0], "loop variable")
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
		return "(ret " + c.exprs(s.Results) + ")"
	case *ast.IncDecStmt:
		return "(incdec " + c.expr(s.X) + " " + quote(s.Tok.String()) + ")"
	case *ast.ExprStmt:
		// go/parser accepts any expression as a statement; the type checker
		// refuses all but calls and receives, and the grammar admits a call
		// only (Go.Surface.exprStmts).
		if _, ok := s.X.(*ast.CallExpr); !ok {
			c.refuse(s, fmt.Sprintf("expression statement %T (want a call)", s.X))
		}
		return "(expr " + c.expr(s.X) + ")"
	}
	c.refuse(s, fmt.Sprintf("statement %T", s))
	return ""
}

// isTypeE reports whether e is a type with no expression reading, as
// Go.Surface.TypeE is: an array or slice type, or a pointer to one.
func isTypeE(e ast.Expr) bool {
	switch t := e.(type) {
	case *ast.ArrayType:
		return true
	case *ast.StarExpr:
		return isTypeE(t.X)
	}
	return false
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
		// A parenthesized type with no expression reading, `(*[4]uint64)` in
		// the conversion `(*[4]uint64)(&x)`, is a type in expression position,
		// as Go.Surface.paren makes a TypeE.
		if isTypeE(e.X) {
			return "(type " + c.typ(e.X) + ")"
		}
		return c.expr(e.X)
	case *ast.StarExpr:
		// `*x` where an expression is wanted is a dereference; `*[4]T`, a
		// pointer type that has no expression reading, is refused here as
		// the grammar refuses it outside parentheses (Go.Surface.star).
		if isTypeE(e.X) {
			c.refuse(e, "pointer type in expression position")
		}
		return "(deref " + c.expr(e.X) + ")"
	case *ast.Ident:
		if e.Name == "_" {
			c.refuse(e, "the blank identifier as a value")
		}
		return "(ident " + quote(e.Name) + ")"
	case *ast.BasicLit:
		if e.Kind != token.INT {
			c.refuse(e, "literal "+e.Kind.String()+" "+e.Value)
		}
		return "(lit " + c.intValue(e).String() + ")"
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			return "(addr " + c.expr(e.X) + ")"
		}
		if !unOps[e.Op] {
			c.refuse(e, "unary operator "+e.Op.String())
		}
		return "(unop " + quote(e.Op.String()) + " " + c.expr(e.X) + ")"
	case *ast.BinaryExpr:
		if !binOps[e.Op] {
			c.refuse(e, "binary operator "+e.Op.String())
		}
		return "(binop " + quote(e.Op.String()) + " " + c.expr(e.X) + " " + c.expr(e.Y) + ")"
	case *ast.CallExpr:
		// A call of any function expression and any arity, as the grammar
		// parses it; a conversion is a call, as go/parser reads it. Only the
		// variadic spread `f(xs...)` has no rule.
		if e.Ellipsis.IsValid() {
			c.refuse(e, "call with a ... argument")
		}
		return "(call " + c.expr(e.Fun) + " " + c.exprs(e.Args) + ")"
	case *ast.SelectorExpr:
		return "(sel " + c.expr(e.X) + " " + quote(e.Sel.Name) + ")"
	case *ast.IndexExpr:
		return "(index " + c.expr(e.X) + " " + c.expr(e.Index) + ")"
	case *ast.CompositeLit:
		// `T{…}`, `pkg.T{…}`, `[N]T{…}`, `[]T{…}`, and an inner literal with
		// its type elided, which go/parser produces only inside an outer
		// literal (Type nil).
		t := "nil"
		if e.Type != nil {
			t = c.typ(e.Type)
		}
		return "(composite " + t + " " + c.elems(e.Elts) + ")"
	}
	c.refuse(e, fmt.Sprintf("expression %T", e))
	return ""
}
