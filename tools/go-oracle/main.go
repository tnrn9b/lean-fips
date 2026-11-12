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
//
// An entry may also carry a function's normalized head ("sigsrc", with the
// pinned file it comes from in "sigfile"), and a package entry carries the
// package's normalized type declarations and package clause ("decls",
// "package", with its pinned files in "declfiles"). After the body lines
// the mode prints `<name>#sig\t(sig ...)` per head, then
// `<name>#types\t(...)` and `<name>#package\t"name"` per package, and checks
// each normalized text against go/parser's reading of the pinned files; see
// `sigLine` and `declLines`. A package entry may also carry the package-level
// declarations a program package's whole functions use ("vars", with the
// package's pinned files in "varfiles"); it prints `<name>#vars\t(...)` after
// the package's `#package` line; see `varsLine`. With "varusers", the names
// of the package's whole functions' entries, it also fails unless every
// pinned package-level declaration those bodies name is in "vars"; see
// `varsComplete`. A package entry for declarations the normalizer rewrote
// (the edwards25519 point and table types, `<package>#link`) carries the
// rewrites' options ("stripqual", "stripnames", "dropfield"), and its pinned
// files are read with the same rewrites made; the normalizer checks that
// they change nothing in a file it did not rewrite (the table file). A
// package entry for the declarations of one file emitted ahead of its
// translation (`<package>#<stem>`; none at present) carries none: its
// pinned file is read as it is.
package main

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"math/big"
	"os"
	"path/filepath"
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
	// SigSrc is the function's normalized head (`<prefix>SigSrc`) and SigFile
	// the pinned file it comes from; see sigLine.
	SigSrc  string `json:"sigsrc,omitempty"`
	SigFile string `json:"sigfile,omitempty"`
	// A package entry has Decls, Package and DeclFiles and no fragment; see
	// declLines.
	Decls     string   `json:"decls,omitempty"`
	Package   string   `json:"package,omitempty"`
	DeclFiles []string `json:"declfiles,omitempty"`
	// Vars, VarFiles and VarUsers: see varsLine and varsComplete.
	Vars     string   `json:"vars,omitempty"`
	VarFiles []string `json:"varfiles,omitempty"`
	VarUsers []string `json:"varusers,omitempty"`
	// ConstsFile, set by tools/oracle-check.sh on an original body whose only
	// rewrite is `const-len`, names the pinned file whose integer constants
	// an array length in the body may name (see converter.consts).
	ConstsFile string `json:"constsfile,omitempty"`
	// StripQual and SplitVars, set by tools/oracle-check.sh on an original
	// body whose rewrites include `field-qual` or `var-split`, render the
	// original with the same rewrite made: a type `q.T` (and `q.T` as an
	// operand) as `T` when q is StripQual, and `var a, b T` as one
	// declaration per name (see converter.stripQual and converter.splitVars).
	StripQual  string   `json:"stripqual,omitempty"`
	StripNames []string `json:"stripnames,omitempty"`
	SplitVars  bool     `json:"splitvars,omitempty"`
	// SplitDefines and VarDefines, set by tools/oracle-check.sh on an
	// original body whose rewrites include `define-split` or `var-define`,
	// render `a, b := e1, e2` as one definition per name and `var x = e` as
	// `x := e` (see converter.splitDefines and converter.varDefines). On a
	// function entry with a head, StripQual and StripNames also make sigLine
	// read the pinned head with the qualifier written away, as the
	// normalizer writes the head (`field-qual` on a nistec head).
	SplitDefines bool `json:"splitdefines,omitempty"`
	VarDefines   bool `json:"vardefines,omitempty"`
	// Renames, on a function entry whose rewrites include `rename`, maps
	// each renamed function's old name to its new one. sigLine reads the
	// pinned head of the function the new name stands for, and renders it
	// under the new name; and, set by tools/oracle-check.sh on an original
	// body, a call of an old name renders as a call of the new one (see
	// converter.renames).
	Renames map[string]string `json:"renames,omitempty"`
	// DropField, on a package entry, is [struct, field, type]: the pinned
	// files' type declarations are read without the zero-size field `field
	// type` of `struct` and without the declaration of `type`, as the
	// normalizer writes them (`drop-incomparable`); with StripQual and
	// StripNames, a package entry's pinned files are read with the
	// qualifier written away too (`field-qual`). See declLines.
	DropField []string `json:"dropfield,omitempty"`
}

// asts prints, in order: one body line per function entry (an entry without
// Decls); then one `<name>#sig` line per function entry with a SigSrc; then a
// `<name>#types` and a `<name>#package` line per package entry. This is the
// order of `lake exe print-asts`.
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
		if e.Decls == "" {
			fmt.Printf("%s\t%s\n", e.Name, astLine(e))
		}
	}
	for _, e := range entries {
		if e.SigSrc != "" {
			fmt.Printf("%s#sig\t%s\n", e.Name, sigLine(e))
		}
	}
	for _, e := range entries {
		if e.Decls != "" {
			types, pkg := declLines(e)
			fmt.Printf("%s#types\t%s\n%s#package\t%s\n", e.Name, types, e.Name, pkg)
			if len(e.VarUsers) > 0 {
				varsComplete(e, entries)
			}
			if e.Vars != "" {
				fmt.Printf("%s#vars\t%s\n", e.Name, varsLine(e))
			}
		}
	}
}

// ---------------------------------------------------------------------------
// Declarations: signatures, type declarations and the package clause, in the
// format of Go.Surface.SSig.toSexp, typeDeclsToSexp and sexpQuote
// (GoFips140Lean/Go/Sexp.lean):
//
//	sig   ::= (sig recv "name" (param ...) (type ...))
//	        | (sig recv "name" (param ...) () (param ...))   named results
//	recv  ::= nil | ("name" type)
//	param ::= (("name" ...) type)
//	        | (("name" ...) (variadic type))      `x ...T`, last only
//	decl  ::= (defn "name" type) | (alias "name" type)
//	types ::= (decl ...)
//
// Each normalized text is also checked against the pinned file it was taken
// from: the text and the file's own declaration must render the same, or the
// run fails naming the function or package. That is what trusts the
// normalizer's declaration step (tools/normalize-go.py, `decl_text`) to Go's
// reading of the source.

// parsedFile is a pinned file as go/parser read it, with its file set.
type parsedFile struct {
	fset *token.FileSet
	f    *ast.File
}

// parsedFiles caches the pinned files a run reads.
var parsedFiles = map[string]parsedFile{}

func parsePinned(path string) (*token.FileSet, *ast.File) {
	if p, ok := parsedFiles[path]; ok {
		return p.fset, p.f
	}
	src, err := os.ReadFile(path)
	if err != nil {
		fail("asts: %v", err)
	}
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, path, src, 0)
	if err != nil {
		fail("asts: %s: %v", path, err)
	}
	parsedFiles[path] = parsedFile{fset, f}
	return fset, f
}

// sigLine renders e.SigSrc, and fails unless the function of the same name
// and receiver in e.SigFile renders the same.
func sigLine(e fragmentEntry) string {
	src := "package p\n" + e.SigSrc + " {}\n"
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, e.Name+".go", src, 0)
	if err != nil {
		fail("asts: %s: the signature does not parse: %v", e.Name, err)
	}
	if len(f.Decls) != 1 {
		fail("asts: %s: the signature is not one declaration", e.Name)
	}
	fn, ok := f.Decls[0].(*ast.FuncDecl)
	if !ok {
		fail("asts: %s: the signature is not a function", e.Name)
	}
	c := &converter{fset: fset, fn: e.Name}
	got := c.sig(fn)
	if e.SigFile == "" {
		fail("asts: %s: a signature with no pinned file", e.Name)
	}
	pfset, pf := parsePinned(e.SigFile)
	pc := &converter{fset: pfset, fn: e.Name + " (pinned file)", consts: pkgConsts(e.SigFile),
		stripQual: e.StripQual, renames: e.Renames}
	if e.StripQual != "" {
		if len(e.StripNames) == 0 {
			fail("asts: %s: stripqual %q with no stripnames", e.Name, e.StripQual)
		}
		pc.stripNames = map[string]bool{}
		for _, n := range e.StripNames {
			pc.stripNames[n] = true
		}
	}
	// A renamed function's head carries its new name; the pinned file
	// declares it under the old one.
	want := fn.Name.Name
	for old, nw := range e.Renames {
		if nw == want {
			want = old
		}
	}
	var match []*ast.FuncDecl
	for _, d := range pf.Decls {
		g, ok := d.(*ast.FuncDecl)
		if ok && g.Name.Name == want && recvBase(g) == recvBase(fn) {
			match = append(match, g)
		}
	}
	if len(match) != 1 {
		fail("asts: %s: %d functions named %s in %s", e.Name, len(match), fn.Name.Name, e.SigFile)
	}
	if want := pc.sig(match[0]); want != got {
		fail("asts: %s: the normalized signature and the pinned file render differently:\n  normalized %s\n  pinned     %s",
			e.Name, got, want)
	}
	return got
}

// recvBase is the receiver's base type name, or "-" for a plain function.
func recvBase(fn *ast.FuncDecl) string {
	if fn.Recv == nil || len(fn.Recv.List) == 0 {
		return "-"
	}
	t := fn.Recv.List[0].Type
	if s, ok := t.(*ast.StarExpr); ok {
		t = s.X
	}
	if id, ok := t.(*ast.Ident); ok {
		return id.Name
	}
	return "?"
}

// sig renders a function's head. The grammar admits one named receiver,
// named parameters, and either unnamed results (one type, or a
// parenthesized list of two or more) or named results; anything else is
// refused.
func (c *converter) sig(fn *ast.FuncDecl) string {
	if fn.Type.TypeParams != nil {
		c.refuse(fn, "type parameters")
	}
	recv := "nil"
	if fn.Recv != nil {
		if len(fn.Recv.List) != 1 || len(fn.Recv.List[0].Names) != 1 {
			c.refuse(fn.Recv, "receiver (want one named receiver)")
		}
		r := fn.Recv.List[0]
		recv = "(" + quote(c.name(r.Names[0], "receiver name")) + " " + c.typ(r.Type) + ")"
	}
	params := make([]string, 0, len(fn.Type.Params.List))
	for i, p := range fn.Type.Params.List {
		if len(p.Names) == 0 {
			c.refuse(p, "parameter with no name")
		}
		names := make([]string, 0, len(p.Names))
		for _, n := range p.Names {
			names = append(names, quote(c.name(n, "parameter name")))
		}
		// A variadic parameter `x ...T`, last in the list, prints its type as
		// (variadic T), as Go.Surface.SSig.toSexp prints a variadic head.
		if el, ok := p.Type.(*ast.Ellipsis); ok {
			if i != len(fn.Type.Params.List)-1 || el.Elt == nil || len(p.Names) != 1 {
				c.refuse(p, "variadic parameter (want one `x ...T`, last)")
			}
			params = append(params, "(("+strings.Join(names, " ")+") (variadic "+c.typ(el.Elt)+"))")
			continue
		}
		params = append(params, "(("+strings.Join(names, " ")+") "+c.typ(p.Type)+")")
	}
	results := []string{}
	named := ""
	if fn.Type.Results != nil {
		rl := fn.Type.Results.List
		if len(rl) > 0 && len(rl[0].Names) > 0 {
			// Named results: Go names every result or none, so each group
			// has names. They print as a sixth item, in the parameters'
			// format (Go.Surface.SSig.toSexp).
			groups := make([]string, 0, len(rl))
			for _, r := range rl {
				if len(r.Names) == 0 {
					c.refuse(r, "result with no name among named results")
				}
				names := make([]string, 0, len(r.Names))
				for _, n := range r.Names {
					names = append(names, quote(c.name(n, "result name")))
				}
				groups = append(groups, "(("+strings.Join(names, " ")+") "+c.typ(r.Type)+")")
			}
			named = " (" + strings.Join(groups, " ") + ")"
		} else {
			// Unnamed results: one type, or a parenthesized list of two or
			// more, each a field with no name (Go.Surface.ResultList). A
			// single type in parentheses, `(int)`, has no grammar rule.
			if len(rl) == 1 && fn.Type.Results.Opening.IsValid() {
				c.refuse(fn.Type.Results, "a single unnamed result in parentheses")
			}
			for _, r := range rl {
				if len(r.Names) != 0 {
					c.refuse(r, "named result among unnamed results")
				}
				results = append(results, c.typ(r.Type))
			}
		}
	}
	name := fn.Name.Name
	if nw, ok := c.renames[name]; ok && fn.Recv == nil {
		name = nw
	}
	return "(sig " + recv + " " + quote(name) + " (" + strings.Join(params, " ") + ") (" +
		strings.Join(results, " ") + ")" + named + ")"
}

// typeDecls renders every top-level type declaration of f, in source order.
func (c *converter) typeDecls(f *ast.File) []string {
	return c.typeDeclsDrop(f, nil, nil)
}

// typeDeclsDrop is typeDecls, except that with drop = [struct, field, type]
// the declaration of `type` (which must be a zero-length array type) and the
// field `field type` of `struct` are left out; hits counts each left out.
func (c *converter) typeDeclsDrop(f *ast.File, drop []string, hits *int) []string {
	var out []string
	for _, d := range f.Decls {
		gd, ok := d.(*ast.GenDecl)
		if !ok || gd.Tok != token.TYPE {
			continue
		}
		if gd.Lparen.IsValid() {
			c.refuse(gd, "grouped type declaration")
		}
		for _, s := range gd.Specs {
			ts := s.(*ast.TypeSpec)
			if ts.TypeParams != nil {
				c.refuse(ts, "type parameters")
			}
			kind := "defn"
			if ts.Assign.IsValid() {
				kind = "alias"
			}
			ty := ts.Type
			if len(drop) == 3 && ts.Name.Name == drop[2] {
				at, ok := ty.(*ast.ArrayType)
				lit, isLit := ast.Expr(nil), false
				if ok {
					lit = at.Len
					bl, okl := lit.(*ast.BasicLit)
					isLit = okl && bl.Value == "0"
				}
				if !isLit {
					c.refuse(ts, "dropped type that is not a zero-length array")
				}
				*hits++
				continue
			}
			if len(drop) == 3 && ts.Name.Name == drop[0] {
				st, ok := ty.(*ast.StructType)
				if !ok {
					c.refuse(ts, "dropped field of a type that is not a struct")
				}
				kept := &ast.FieldList{Opening: st.Fields.Opening, Closing: st.Fields.Closing}
				for _, fl := range st.Fields.List {
					id, isId := fl.Type.(*ast.Ident)
					if len(fl.Names) == 1 && fl.Names[0].Name == drop[1] && isId && id.Name == drop[2] {
						*hits++
						continue
					}
					kept.List = append(kept.List, fl)
				}
				ty = &ast.StructType{Struct: st.Struct, Fields: kept}
			}
			out = append(out, "("+kind+" "+quote(c.name(ts.Name, "type name"))+" "+c.declType(ty)+")")
		}
	}
	return out
}

// declType is typ, and a struct type: named fields and embedded fields named
// by an identifier, no tags. A field that
// declares several names (`lo, hi uint64`) renders as one field per name,
// the same type by the Go specification; the normalizer writes it that way
// (`split_field_names` in tools/normalize-go.py), and the pinned file's
// form renders the same here.
func (c *converter) declType(e ast.Expr) string {
	st, ok := e.(*ast.StructType)
	if !ok {
		return c.typ(e)
	}
	fields := []string{}
	for _, fl := range st.Fields.List {
		if fl.Tag != nil {
			c.refuse(fl, "struct field tag")
		}
		// An embedded field `T` is the field named by its type, `T T`, as
		// Go.Surface.embedField reads it. Only an identifier is embedded
		// (not `*T` or `pkg.T`).
		if len(fl.Names) == 0 {
			id, ok := fl.Type.(*ast.Ident)
			if !ok || id.Name == "_" {
				c.refuse(fl, "embedded field (want an identifier)")
			}
			fields = append(fields, "("+quote(id.Name)+" "+c.typ(id)+")")
			continue
		}
		// A named field spelled like an embedded one, `T T`, would print as
		// one, and Go.lowerProgFn would promote its fields
		// (Lower.promoted?), which Go does not; refused, so that every field
		// printed as `T T` is embedded.
		if id, ok := fl.Type.(*ast.Ident); ok {
			for _, n := range fl.Names {
				if n.Name == id.Name {
					c.refuse(fl, "named field "+n.Name+" of its own type name (it would read as an embedded field)")
				}
			}
		}
		for _, n := range fl.Names {
			fields = append(fields, "("+quote(c.name(n, "field name"))+" "+c.typ(fl.Type)+")")
		}
	}
	return "(struct (" + strings.Join(fields, " ") + "))"
}

// declLines renders e.Decls and e.Package, and fails unless the pinned files
// e.DeclFiles, in order, hold the same type declarations and each has the
// same package clause.
func declLines(e fragmentEntry) (string, string) {
	src := e.Package + "\n" + e.Decls + "\n"
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, e.Name+".go", src, 0)
	if err != nil {
		fail("asts: %s: the declarations do not parse: %v", e.Name, err)
	}
	c := &converter{fset: fset, fn: e.Name}
	for _, d := range f.Decls {
		if gd, ok := d.(*ast.GenDecl); !ok || gd.Tok != token.TYPE {
			c.refuse(d, "declaration other than `type`")
		}
	}
	got := c.typeDecls(f)
	if len(e.DeclFiles) == 0 {
		fail("asts: %s: declarations with no pinned files", e.Name)
	}
	var want []string
	if len(e.DropField) != 0 && len(e.DropField) != 3 {
		fail("asts: %s: dropfield wants [struct, field, type]", e.Name)
	}
	hits := 0
	for _, path := range e.DeclFiles {
		pfset, pf := parsePinned(path)
		if pf.Name.Name != f.Name.Name {
			fail("asts: %s: %s has package %s, the clause says %s", e.Name, path, pf.Name.Name, f.Name.Name)
		}
		// An array length written as an integer constant of the file
		// (`x [chunk]byte`) renders as its value, as the normalizer writes
		// it (`const-len`).
		pc := &converter{fset: pfset, fn: e.Name + " (" + path + ")", stripQual: e.StripQual,
			consts: pkgConsts(path)}
		if e.StripQual != "" {
			if len(e.StripNames) == 0 {
				fail("asts: %s: stripqual %q with no stripnames", e.Name, e.StripQual)
			}
			pc.stripNames = map[string]bool{}
			for _, n := range e.StripNames {
				pc.stripNames[n] = true
			}
		}
		want = append(want, pc.typeDeclsDrop(pf, e.DropField, &hits)...)
	}
	if len(e.DropField) == 3 && hits != 2 {
		fail("asts: %s: dropfield %v left out %d declarations and fields, want the type and the field",
			e.Name, e.DropField, hits)
	}
	gs, ws := "("+strings.Join(got, " ")+")", "("+strings.Join(want, " ")+")"
	if gs != ws {
		fail("asts: %s: the normalized type declarations and the pinned files render differently:\n  normalized %s\n  pinned     %s",
			e.Name, gs, ws)
	}
	return gs, quote(f.Name.Name)
}

// varsLine renders e.Vars, the package-level declarations a program
// package's whole functions use, as the statements of a function body (the
// `go` grammar reads them as statements: `const x T = e`, and `x := e` for
// the package variable `var x = e`, which has no rule of its own). It fails
// unless the pinned files e.VarFiles, in order, declare the same names in
// the same order with the same renderings, each `var x = e` (one name, no
// type, one value) read as `x := e` and each `const` as it is.
func varsLine(e fragmentEntry) string {
	render := func(what, body string) (string, []string) {
		src := "package p\nfunc F() {\n" + body + "\n}\n"
		fset := token.NewFileSet()
		f, err := parser.ParseFile(fset, e.Name+"-vars.go", src, 0)
		if err != nil {
			fail("asts: %s: the %s declarations do not parse: %v", e.Name, what, err)
		}
		fn := f.Decls[0].(*ast.FuncDecl)
		var names []string
		for _, st := range fn.Body.List {
			switch st := st.(type) {
			case *ast.DeclStmt:
				gd, ok := st.Decl.(*ast.GenDecl)
				if !ok || gd.Tok != token.CONST || len(gd.Specs) != 1 {
					fail("asts: %s: a %s declaration other than one `const`", e.Name, what)
				}
				names = append(names, gd.Specs[0].(*ast.ValueSpec).Names[0].Name)
			case *ast.AssignStmt:
				if st.Tok != token.DEFINE || len(st.Lhs) != 1 {
					fail("asts: %s: a %s declaration other than `x := e`", e.Name, what)
				}
				id, ok := st.Lhs[0].(*ast.Ident)
				if !ok {
					fail("asts: %s: a %s declaration other than `x := e`", e.Name, what)
				}
				names = append(names, id.Name)
			default:
				fail("asts: %s: a %s declaration of form %T", e.Name, what, st)
			}
		}
		c := &converter{fset: fset, fn: e.Name + "#vars (" + what + ")"}
		return c.stmts(fn.Body.List), names
	}
	got, names := render("normalized", e.Vars)
	want := map[string]bool{}
	for _, n := range names {
		want[n] = true
	}
	if len(e.VarFiles) == 0 {
		fail("asts: %s: package declarations with no pinned files", e.Name)
	}
	var parts []string
	for _, path := range e.VarFiles {
		src, err := os.ReadFile(path)
		if err != nil {
			fail("asts: %v", err)
		}
		pfset, pf := parsePinned(path)
		text := func(n ast.Node) string {
			return string(src[pfset.Position(n.Pos()).Offset:pfset.Position(n.End()).Offset])
		}
		for _, d := range pf.Decls {
			gd, ok := d.(*ast.GenDecl)
			if !ok || (gd.Tok != token.CONST && gd.Tok != token.VAR) {
				continue
			}
			for _, sp := range gd.Specs {
				vs := sp.(*ast.ValueSpec)
				hit := false
				for _, n := range vs.Names {
					hit = hit || want[n.Name]
				}
				if !hit {
					continue
				}
				// A spec of a grouped constant declaration whose specs are
				// all simple (simpleConstGroup) stands alone as `const NAME
				// = e`, as the normalizer splits it (`const_group_specs`).
				grouped := gd.Lparen.IsValid() && simpleConstGroup(gd)
				if (gd.Lparen.IsValid() && !grouped) || len(vs.Names) != 1 || len(vs.Values) != 1 {
					fail("asts: %s: %s: the declaration of %s is not one ungrouped name and value",
						e.Name, path, vs.Names[0].Name)
				}
				switch {
				case grouped:
					parts = append(parts, "const "+vs.Names[0].Name+" = "+text(vs.Values[0]))
				case gd.Tok == token.CONST:
					parts = append(parts, text(gd))
				default:
					if vs.Type != nil {
						fail("asts: %s: %s: var %s has a type (want `var x = e`)", e.Name, path, vs.Names[0].Name)
					}
					parts = append(parts, vs.Names[0].Name+" := "+ellipsisLen(vs.Values[0], text))
				}
			}
		}
	}
	pinned, _ := render("pinned", strings.Join(parts, "\n"))
	if pinned != got {
		fail("asts: %s: the normalized package declarations and the pinned files render differently:\n  normalized %s\n  pinned     %s",
			e.Name, got, pinned)
	}
	return got
}

// ellipsisLen is the text of a package variable's value, with an array
// literal `[...]T{e1, …, eN}` at its head written `[N]T{e1, …, eN}`: by the
// Go specification `[...]` is the number of elements, as the normalizer
// writes it (`ellipsis_len` in tools/normalize-go.py). A keyed element is
// refused, as the normalizer refuses it.
func ellipsisLen(v ast.Expr, text func(ast.Node) string) string {
	cl, ok := v.(*ast.CompositeLit)
	if !ok {
		return text(v)
	}
	at, ok := cl.Type.(*ast.ArrayType)
	if !ok {
		return text(v)
	}
	if _, ok := at.Len.(*ast.Ellipsis); !ok {
		return text(v)
	}
	for _, el := range cl.Elts {
		if _, keyed := el.(*ast.KeyValueExpr); keyed {
			fail("asts: a keyed `[...]T` literal in a package variable")
		}
	}
	whole := text(cl)
	// The literal from its `{` on, after the element type.
	brace := int(cl.Lbrace - cl.Pos())
	return fmt.Sprintf("[%d]%s%s", len(cl.Elts), text(at.Elt), whole[brace:])
}

// varsComplete fails unless every package-level `const` or `var` of the
// pinned files e.VarFiles that a body of the function entries named in
// e.VarUsers names is declared in e.Vars. A name is an identifier of the
// body that is not a selector's field or method. A local of the same name
// makes this ask for a declaration the body does not read, which only
// over-approximates, as the normalizer's choice does.
func varsComplete(e fragmentEntry, entries []fragmentEntry) {
	byName := map[string]fragmentEntry{}
	for _, f := range entries {
		if f.Decls == "" {
			byName[f.Name] = f
		}
	}
	used := map[string]bool{}
	for _, u := range e.VarUsers {
		f, ok := byName[u]
		if !ok {
			fail("asts: %s: varusers names %s, which is not a function entry", e.Name, u)
		}
		src := "package p\nfunc F" + f.Signature + " {\n" + f.Fragment + "\n}\n"
		fset := token.NewFileSet()
		pf, err := parser.ParseFile(fset, f.Name+".go", src, 0)
		if err != nil {
			fail("asts: %s: does not parse: %v", f.Name, err)
		}
		body := pf.Decls[0].(*ast.FuncDecl).Body
		sels := map[*ast.Ident]bool{}
		ast.Inspect(body, func(n ast.Node) bool {
			if se, ok := n.(*ast.SelectorExpr); ok {
				sels[se.Sel] = true
			}
			return true
		})
		ast.Inspect(body, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && !sels[id] {
				used[id.Name] = true
			}
			return true
		})
	}
	have := map[string]bool{}
	if e.Vars != "" {
		src := "package p\nfunc F() {\n" + e.Vars + "\n}\n"
		fset := token.NewFileSet()
		pf, err := parser.ParseFile(fset, e.Name+"-vars.go", src, 0)
		if err != nil {
			fail("asts: %s: the normalized declarations do not parse: %v", e.Name, err)
		}
		for _, st := range pf.Decls[0].(*ast.FuncDecl).Body.List {
			switch st := st.(type) {
			case *ast.DeclStmt:
				if gd, ok := st.Decl.(*ast.GenDecl); ok {
					for _, sp := range gd.Specs {
						if vs, ok := sp.(*ast.ValueSpec); ok {
							for _, n := range vs.Names {
								have[n.Name] = true
							}
						}
					}
				}
			case *ast.AssignStmt:
				for _, l := range st.Lhs {
					if id, ok := l.(*ast.Ident); ok {
						have[id.Name] = true
					}
				}
			}
		}
	}
	if len(e.VarFiles) == 0 {
		fail("asts: %s: whole functions with no pinned files to read declarations from", e.Name)
	}
	for _, path := range e.VarFiles {
		_, pf := parsePinned(path)
		for _, d := range pf.Decls {
			gd, ok := d.(*ast.GenDecl)
			if !ok || (gd.Tok != token.CONST && gd.Tok != token.VAR) {
				continue
			}
			for _, sp := range gd.Specs {
				for _, n := range sp.(*ast.ValueSpec).Names {
					// The blank identifier declares nothing a body can name.
					if n.Name != "_" && used[n.Name] && !have[n.Name] {
						fail("asts: %s: the package declaration of %s in %s, which a whole function names, is missing from the normalized declarations",
							e.Name, n.Name, path)
					}
				}
			}
		}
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
	c := &converter{fset: fset, fn: e.Name, stripQual: e.StripQual, splitVars: e.SplitVars,
		splitDefines: e.SplitDefines, varDefines: e.VarDefines, renames: e.Renames}
	if e.StripQual != "" {
		if len(e.StripNames) == 0 {
			fail("asts: %s: stripqual %q with no stripnames", e.Name, e.StripQual)
		}
		c.stripNames = map[string]bool{}
		for _, n := range e.StripNames {
			c.stripNames[n] = true
		}
	}
	if e.ConstsFile != "" {
		c.consts = pkgConsts(e.ConstsFile)
	}
	return c.stmts(fn.Body.List)
}

type converter struct {
	fset *token.FileSet
	fn   string
	// consts holds the package-level `const NAME = <integer literal>`
	// declarations of a pinned file, set only when reading one (sigLine)
	// or an original body named with it (ConstsFile), so that an array length written as such a name, `[p256ElementLen]byte`,
	// renders as its value, as the type checker reads it. The normalizer
	// writes the value in place of the name (`const-len` in
	// tools/normalize-go.py), and a normalized text is read with no
	// constants, so a name left there is refused.
	consts map[string]*big.Int
	// stripQual, set only when reading an original body named with it
	// (StripQual), is a package qualifier written away: `field.Element`
	// renders as `Element` does, in a type and as an operand (`new(…)`),
	// for the names in stripNames only; any other selector on the qualifier
	// is refused, as the normalizer (`field-qual` in tools/normalize-go.py)
	// refuses it, so a widened name list on one side shows as a refusal.
	stripQual  string
	stripNames map[string]bool
	// splitVars, set only when reading an original body named with it
	// (SplitVars), renders `var a, b T` (several names, a type, no value)
	// as the declarations `var a T` and `var b T`, as the normalizer writes
	// it (`var-split`).
	splitVars bool
	// splitDefines, set only when reading an original body named with it
	// (SplitDefines), renders `a, b := e1, e2` (as many values as names, two
	// or more, no name `_`) as the definitions `a := e1` and `b := e2`, as
	// the normalizer writes it (`define-split`, which also refuses a value
	// that names a defined name; so is this rendering, here).
	splitDefines bool
	// varDefines, set only when reading an original body named with it
	// (VarDefines), renders `var x = e` (one name, no type, one value) as
	// `x := e`, as the normalizer writes it (`var-define`).
	varDefines bool
	// renames, set when reading a pinned head (sigLine) or an original body
	// named with it (Renames), maps a renamed function's old name to its
	// new one: the head of a plain function of an old name renders with
	// the new name, and a call whose callee is an old name (an identifier)
	// renders as a call of the new one, as the normalizer writes them
	// (`rename`).
	renames map[string]string
}

// simpleConstGroup reports whether every spec of the grouped constant
// declaration gd has one name, no type and one value that does not name
// `iota`: the groups the normalizer splits into one declaration per spec
// (`const_group_specs` in tools/normalize-go.py). A spec without a value
// repeats the one before it, and `iota` counts the specs, so standing alone
// either would mean something else.
func simpleConstGroup(gd *ast.GenDecl) bool {
	if gd.Tok != token.CONST || !gd.Lparen.IsValid() || len(gd.Specs) == 0 {
		return false
	}
	for _, sp := range gd.Specs {
		vs := sp.(*ast.ValueSpec)
		if vs.Type != nil || len(vs.Names) != 1 || len(vs.Values) != 1 {
			return false
		}
		iota := false
		ast.Inspect(vs.Values[0], func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && id.Name == "iota" {
				iota = true
			}
			return true
		})
		if iota {
			return false
		}
	}
	return true
}

// fileConsts collects f's top-level `const NAME = <integer literal>`
// declarations (untyped, one name; ungrouped, or a spec of a group that
// simpleConstGroup accepts), for converter.consts.
func fileConsts(f *ast.File) map[string]*big.Int {
	out := map[string]*big.Int{}
	for _, d := range f.Decls {
		gd, ok := d.(*ast.GenDecl)
		if !ok || gd.Tok != token.CONST {
			continue
		}
		if gd.Lparen.IsValid() && !simpleConstGroup(gd) {
			continue
		}
		if !gd.Lparen.IsValid() && len(gd.Specs) != 1 {
			continue
		}
		for _, sp := range gd.Specs {
			vs := sp.(*ast.ValueSpec)
			if vs.Type != nil || len(vs.Names) != 1 || len(vs.Values) != 1 {
				continue
			}
			lit, ok := vs.Values[0].(*ast.BasicLit)
			if !ok || lit.Kind != token.INT {
				continue
			}
			if n, ok := new(big.Int).SetString(lit.Value, 0); ok {
				out[vs.Names[0].Name] = n
			}
		}
	}
	return out
}

// pkgConsts collects, as fileConsts does, the constants of the pinned file
// at path and of every other `.go` file of its directory that declares the
// same package: a file names its package's constants (gcm_generic.go's
// `[gcmBlockSize]byte` names gcm.go's), and the normalizer reads them so
// too (`const-len` in tools/normalize-go.py). Two files that give one name
// different values are refused.
func pkgConsts(path string) map[string]*big.Int {
	_, pf := parsePinned(path)
	out := fileConsts(pf)
	dir := filepath.Dir(path)
	ents, err := os.ReadDir(dir)
	if err != nil {
		fail("asts: %v", err)
	}
	for _, ent := range ents {
		q := filepath.Join(dir, ent.Name())
		if ent.IsDir() || !strings.HasSuffix(ent.Name(), ".go") || q == filepath.Clean(path) {
			continue
		}
		_, qf := parsePinned(q)
		if qf.Name.Name != pf.Name.Name {
			continue
		}
		for n, v := range fileConsts(qf) {
			if w, ok := out[n]; ok && w.Cmp(v) != 0 {
				fail("asts: %s and %s give the constant %s two values", path, q, n)
			}
			out[n] = v
		}
	}
	return out
}

// constLen is the value of an array length that is a constant expression
// of integer literals and the names in consts joined by `+`, `-` and `*`
// (with parentheses), holding at least one operator, when it is not
// negative: `[128 + 16]byte`, as the normalizer writes it (`const-len`,
// `const_len_expr` in tools/normalize-go.py). nil otherwise.
func (c *converter) constLen(e ast.Expr) *big.Int {
	var eval func(e ast.Expr) *big.Int
	eval = func(e ast.Expr) *big.Int {
		switch e := e.(type) {
		case *ast.ParenExpr:
			return eval(e.X)
		case *ast.BasicLit:
			if e.Kind != token.INT {
				return nil
			}
			n, ok := new(big.Int).SetString(e.Value, 0)
			if !ok {
				return nil
			}
			return n
		case *ast.Ident:
			return c.consts[e.Name]
		case *ast.BinaryExpr:
			l, r := eval(e.X), eval(e.Y)
			if l == nil || r == nil {
				return nil
			}
			switch e.Op {
			case token.ADD:
				return new(big.Int).Add(l, r)
			case token.SUB:
				return new(big.Int).Sub(l, r)
			case token.MUL:
				return new(big.Int).Mul(l, r)
			}
		}
		return nil
	}
	op := false
	ast.Inspect(e, func(n ast.Node) bool {
		if _, ok := n.(*ast.BinaryExpr); ok {
			op = true
		}
		return true
	})
	if !op {
		return nil
	}
	v := eval(e)
	if v == nil || v.Sign() < 0 {
		return nil
	}
	return v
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
		if c.stripQual != "" && pkg.Name == c.stripQual {
			if !c.stripNames[t.Sel.Name] {
				c.refuse(t, "selector "+pkg.Name+"."+t.Sel.Name+" on the qualifier written away")
			}
			return "(named nil " + quote(t.Sel.Name) + ")"
		}
		return "(named " + quote(pkg.Name) + " " + quote(t.Sel.Name) + ")"
	case *ast.ArrayType:
		if t.Len == nil {
			return "(slice " + c.typ(t.Elt) + ")"
		}
		if id, isId := t.Len.(*ast.Ident); isId && c.consts[id.Name] != nil {
			return "(array " + c.consts[id.Name].String() + " " + c.typ(t.Elt) + ")"
		}
		// A constant expression, read only in a pinned text (where consts
		// is set), as the normalizer writes its value (`const-len`).
		if c.consts != nil {
			if v := c.constLen(t.Len); v != nil {
				return "(array " + v.String() + " " + c.typ(t.Elt) + ")"
			}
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
		// `const x = e`: one name, no type, one value, not grouped, as
		// Go.Surface.mkConst builds it (`(const "x" expr)`); with a type,
		// `const x T = e`, as Go.Surface.mkTypedConst builds it
		// (`(tconst "x" type expr)`).
		if ok && gd.Tok == token.CONST {
			if len(gd.Specs) != 1 || gd.Lparen.IsValid() {
				c.refuse(s, "const declaration (want one ungrouped `const x = e` or `const x T = e`)")
			}
			cs := gd.Specs[0].(*ast.ValueSpec)
			if len(cs.Names) != 1 || len(cs.Values) != 1 {
				c.refuse(cs, "const declaration (want one name and one value: `const x = e` or `const x T = e`)")
			}
			if cs.Type != nil {
				return "(tconst " + quote(c.name(cs.Names[0], "const name")) + " " + c.typ(cs.Type) +
					" " + c.expr(cs.Values[0]) + ")"
			}
			return "(const " + quote(c.name(cs.Names[0], "const name")) + " " + c.expr(cs.Values[0]) + ")"
		}
		if !ok || gd.Tok != token.VAR || len(gd.Specs) != 1 {
			c.refuse(s, "declaration (want one `var x T` or `const x = e`)")
		}
		vs := gd.Specs[0].(*ast.ValueSpec)
		if c.varDefines && vs.Type == nil && len(vs.Names) == 1 && len(vs.Values) == 1 {
			return "(define (" + quote(c.name(vs.Names[0], "var name")) + ") (" +
				c.expr(vs.Values[0]) + "))"
		}
		if vs.Type == nil {
			c.refuse(vs, "var declaration (want a type: `var x T`, `var a, b T` or `var x T = e`)")
		}
		// `var x T` is (vardecl ...); several names or any value is
		// (varspec ...), as Go.Surface.mkVarDecl and mkVarInit build them.
		if len(vs.Names) == 1 && len(vs.Values) == 0 {
			return "(vardecl " + quote(c.name(vs.Names[0], "var name")) + " " + c.typ(vs.Type) + ")"
		}
		if c.splitVars && len(vs.Values) == 0 {
			decls := make([]string, 0, len(vs.Names))
			for _, n := range vs.Names {
				decls = append(decls, "(vardecl "+quote(c.name(n, "var name"))+" "+c.typ(vs.Type)+")")
			}
			return strings.Join(decls, " ")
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
			if c.splitDefines && len(s.Lhs) >= 2 && len(s.Lhs) == len(s.Rhs) {
				defined := map[string]bool{}
				for _, l := range s.Lhs {
					n := l.(*ast.Ident).Name
					if n == "_" || defined[n] {
						c.refuse(s, "split define with `_` or a name defined twice")
					}
					defined[n] = true
				}
				for _, r := range s.Rhs {
					ast.Inspect(r, func(n ast.Node) bool {
						if se, ok := n.(*ast.SelectorExpr); ok {
							ast.Inspect(se.X, func(m ast.Node) bool {
								if id, ok := m.(*ast.Ident); ok && defined[id.Name] {
									c.refuse(s, "split define whose value names a defined name")
								}
								return true
							})
							return false
						}
						if id, ok := n.(*ast.Ident); ok && defined[id.Name] {
							c.refuse(s, "split define whose value names a defined name")
						}
						return true
					})
				}
				defs := make([]string, 0, len(s.Lhs))
				for k, l := range s.Lhs {
					defs = append(defs, "(define ("+quote(l.(*ast.Ident).Name)+") ("+c.expr(s.Rhs[k])+"))")
				}
				return strings.Join(defs, " ")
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
		// The general `if`, as Go.Surface.mkIf, mkIfElse and mkElseIf build
		// it: with no `else`, a body that is one `return` with results is
		// (ifreturn ...), one `panic("msg")` is (ifpanic ...), and any other
		// body is (ifthen c (stmts)); with an `else` block or an `else if`,
		// (ifelse c (stmts) (stmts)), the `else if` being the one inner `if`.
		// An init statement and an empty block are refused, as the grammar
		// has no rule for them.
		if s.Init != nil {
			c.refuse(s, "if with an init statement")
		}
		if len(s.Body.List) == 0 {
			c.refuse(s, "if with an empty block")
		}
		cond := c.expr(s.Cond)
		if s.Else != nil {
			switch e := s.Else.(type) {
			case *ast.BlockStmt:
				if len(e.List) == 0 {
					c.refuse(e, "else with an empty block")
				}
				return "(ifelse " + cond + " " + c.stmts(s.Body.List) + " " + c.stmts(e.List) + ")"
			case *ast.IfStmt:
				return "(ifelse " + cond + " " + c.stmts(s.Body.List) + " (" + c.stmt(e) + "))"
			default:
				c.refuse(s.Else, fmt.Sprintf("else %T", s.Else))
			}
		}
		if len(s.Body.List) == 1 {
			switch b := s.Body.List[0].(type) {
			case *ast.ReturnStmt:
				if len(b.Results) > 0 {
					return "(ifreturn " + cond + " " + c.exprs(b.Results) + ")"
				}
			case *ast.ExprStmt:
				if msg, ok := c.panicMsg(b); ok {
					return "(ifpanic " + cond + " " + quote(msg) + ")"
				}
			}
		}
		return "(ifthen " + cond + " " + c.stmts(s.Body.List) + ")"
	case *ast.SwitchStmt:
		// `switch tag { case …: …; default: … }`, as Go.Surface.mkSwitch
		// builds it: each clause (case (exprs) (stmts)) or (default (stmts)),
		// in source order. An init statement and a switch with no tag are
		// refused, as the grammar has no rule for them; `fallthrough` is
		// refused by the branch case below.
		if s.Init != nil {
			c.refuse(s, "switch with an init statement")
		}
		if s.Tag == nil {
			c.refuse(s, "switch with no tag")
		}
		parts := make([]string, 0, len(s.Body.List))
		for _, cl := range s.Body.List {
			cc := cl.(*ast.CaseClause)
			if cc.List == nil {
				parts = append(parts, "(default "+c.stmts(cc.Body)+")")
			} else {
				parts = append(parts, "(case "+c.exprs(cc.List)+" "+c.stmts(cc.Body)+")")
			}
		}
		return "(switch " + c.expr(s.Tag) + " (" + strings.Join(parts, " ") + "))"
	case *ast.ForStmt:
		// `for c { body }`, the condition loop (Go.Surface.SStmt.forCond).
		// `for { }` is refused, as the grammar has no rule for it.
		if s.Init == nil && s.Post == nil {
			if s.Cond == nil {
				c.refuse(s, "for with no condition")
			}
			if len(s.Body.List) == 0 {
				c.refuse(s, "for with an empty block")
			}
			return "(forcond " + c.expr(s.Cond) + " " + c.stmts(s.Body.List) + ")"
		}
		// The three-clause header, as Go.Surface.mkForCount reads it. The
		// counted loop `for i := k; i < bound; i++`, k an integer literal and
		// the three names one, is (forcount ...) for k = 0 and
		// (forfrom "i" k ...) otherwise, as `for i := 1; i < 5; i++` in
		// Pow22523; any other header is the general three-clause loop,
		// (forthree (init) cond (post) (body)), as Go.Surface.mkForThree
		// builds it: the init empty, one `x := e` or one `x = e`; a
		// condition; the post statement `x++`, `x--` or `x += e`. A missing
		// condition or post statement, and any other init or post, are
		// refused: the grammar has no rule for them.
		if s.Cond == nil || s.Post == nil {
			c.refuse(s, "for (want a condition and a post statement)")
		}
		if len(s.Body.List) == 0 {
			c.refuse(s, "for with an empty block")
		}
		if init, ok := s.Init.(*ast.AssignStmt); ok && init.Tok == token.DEFINE &&
			len(init.Lhs) == 1 && len(init.Rhs) == 1 {
			start, isLit := unparen(init.Rhs[0]).(*ast.BasicLit)
			cond, isBin := unparen(s.Cond).(*ast.BinaryExpr)
			post, isInc := s.Post.(*ast.IncDecStmt)
			if i, isId := init.Lhs[0].(*ast.Ident); isId && isLit && start.Kind == token.INT &&
				isBin && cond.Op == token.LSS && sameIdent(cond.X, i.Name) &&
				isInc && post.Tok == token.INC && sameIdent(post.X, i.Name) {
				name := c.name(i, "loop variable")
				k := c.intValue(start)
				if k.Sign() == 0 {
					return "(forcount " + quote(name) + " " + c.expr(cond.Y) + " " + c.stmts(s.Body.List) + ")"
				}
				return "(forfrom " + quote(name) + " " + k.String() + " " + c.expr(cond.Y) + " " +
					c.stmts(s.Body.List) + ")"
			}
		}
		init := ""
		if s.Init != nil {
			a, ok := s.Init.(*ast.AssignStmt)
			if !ok || (a.Tok != token.DEFINE && a.Tok != token.ASSIGN) || len(a.Lhs) != 1 || len(a.Rhs) != 1 {
				c.refuse(s.Init, "for init (want nothing, one `x := e` or one `x = e`)")
			}
			if _, isId := a.Lhs[0].(*ast.Ident); !isId {
				c.refuse(s.Init, "for init (want a name on the left)")
			}
			init = c.stmt(a)
		}
		switch p := s.Post.(type) {
		case *ast.IncDecStmt:
			if _, isId := unparen(p.X).(*ast.Ident); !isId {
				c.refuse(p, "for post statement (want `x++`, `x--` or `x += e` on a name)")
			}
		case *ast.AssignStmt:
			if len(p.Lhs) != 1 || len(p.Rhs) != 1 || p.Tok != token.ADD_ASSIGN {
				c.refuse(p, "for post statement (want `x++`, `x--` or `x += e` on a name)")
			}
			if _, isId := unparen(p.Lhs[0]).(*ast.Ident); !isId {
				c.refuse(p, "for post statement (want `x++`, `x--` or `x += e` on a name)")
			}
		default:
			c.refuse(s.Post, "for post statement (want `x++`, `x--` or `x += e` on a name)")
		}
		return "(forthree (" + init + ") " + c.expr(s.Cond) + " (" + c.stmt(s.Post) + ") " +
			c.stmts(s.Body.List) + ")"
	case *ast.RangeStmt:
		// `for k := range e` and `for k, v := range e`, as
		// Go.Surface.SStmt.forRange holds them: the key is a name, `:=`
		// declares it (and the value), and `for range e` and `=` are refused.
		if s.Key == nil || s.Tok != token.DEFINE {
			c.refuse(s, "range (want `for k := range e` or `for k, v := range e`)")
		}
		k := quote(c.ident(s.Key, "range key"))
		v := "nil"
		if s.Value != nil {
			v = quote(c.ident(s.Value, "range value"))
		}
		return "(forrange " + k + " " + v + " " + c.expr(s.X) + " " + c.stmts(s.Body.List) + ")"
	case *ast.BranchStmt:
		// `break` and `continue`, with or without a label; `goto` and
		// `fallthrough` are refused.
		label := "nil"
		if s.Label != nil {
			label = quote(s.Label.Name)
		}
		switch s.Tok {
		case token.BREAK:
			return "(break " + label + ")"
		case token.CONTINUE:
			return "(continue " + label + ")"
		}
		c.refuse(s, "branch statement "+s.Tok.String())
	case *ast.ReturnStmt:
		return "(ret " + c.exprs(s.Results) + ")"
	case *ast.IncDecStmt:
		return "(incdec " + c.expr(s.X) + " " + quote(s.Tok.String()) + ")"
	case *ast.ExprStmt:
		// `panic("msg")` is (panic "msg"), as Go.Surface.mkPanic builds it.
		if msg, ok := c.panicMsg(s); ok {
			return "(panic " + quote(msg) + ")"
		}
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

// makeCall renders `make([]T, k)` as Go.Surface.mkMake builds it from the
// grammar's `make` rule: (call (ident "make") ((type (slice T)) k)), for an
// element type the rule reads as an expression (a name, `pkg.T` or a pointer
// to one, makeElem). Any other `make` is refused: the rule does not parse a
// type not written `[]T` (a map, an array), and the forms it parses without
// a length or with a capacity are refused by the lowering.
func (c *converter) makeCall(e *ast.CallExpr) string {
	if len(e.Args) != 2 {
		c.refuse(e, "make other than make([]T, k)")
	}
	at, ok := e.Args[0].(*ast.ArrayType)
	if !ok || at.Len != nil || !makeElem(at.Elt) {
		c.refuse(e, "make of a type other than []T, T a name, pkg.T or a pointer to one")
	}
	return "(call (ident \"make\") ((type " + c.typ(at) + ") " + c.expr(e.Args[1]) + "))"
}

// makeElem reports whether e is an element type the grammar's `make` rule
// reads (Go.Surface.makeElem?): a name, `pkg.T`, or a pointer to one.
func makeElem(e ast.Expr) bool {
	switch t := e.(type) {
	case *ast.Ident:
		return true
	case *ast.SelectorExpr:
		_, ok := t.X.(*ast.Ident)
		return ok
	case *ast.StarExpr:
		return makeElem(t.X)
	}
	return false
}

// strLit is the value of a string literal the grammar's string leaf reads: an
// interpreted literal with no backslash escape (the leaf refuses one, as
// Lean's escapes and Go's differ). A raw literal is refused too: the grammar
// has no rule for one.
func (c *converter) strLit(lit *ast.BasicLit) string {
	if strings.HasPrefix(lit.Value, "`") {
		c.refuse(lit, "raw string literal")
	}
	if strings.Contains(lit.Value, `\`) {
		c.refuse(lit, "string literal with a backslash escape")
	}
	s, err := strconv.Unquote(lit.Value)
	if err != nil {
		c.refuse(lit, "string literal: "+err.Error())
	}
	return s
}

// panicMsg reports whether the statement is `panic("msg")` with a string
// literal, and its message. `panic` is an atom of the grammar, so a call of
// it with any other argument has no rule.
func (c *converter) panicMsg(s *ast.ExprStmt) (string, bool) {
	call, ok := s.X.(*ast.CallExpr)
	if !ok {
		return "", false
	}
	id, isId := call.Fun.(*ast.Ident)
	if !isId || id.Name != "panic" || len(call.Args) != 1 || call.Ellipsis.IsValid() {
		return "", false
	}
	lit, isLit := call.Args[0].(*ast.BasicLit)
	if !isLit || lit.Kind != token.STRING {
		c.refuse(call, "panic with an argument that is not a string literal")
	}
	msg, err := strconv.Unquote(lit.Value)
	if err != nil {
		c.refuse(lit, "string literal: "+err.Error())
	}
	return msg, true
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

// unparen strips the parentheses around an expression, as the grammar does
// (Go.Surface.paren is the identity on an expression).
func unparen(e ast.Expr) ast.Expr {
	for {
		p, ok := e.(*ast.ParenExpr)
		if !ok {
			return e
		}
		e = p.X
	}
}

// sameIdent reports whether e, its parentheses stripped, is the identifier
// name.
func sameIdent(e ast.Expr, name string) bool {
	id, ok := unparen(e).(*ast.Ident)
	return ok && id.Name == name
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
		// parses it; a conversion is a call, as go/parser reads it. A call
		// whose last argument is spread, `f(a, xs...)`, is (callspread ...),
		// as Go.Surface.mkCallSpread builds it.
		if e.Ellipsis.IsValid() {
			return "(callspread " + c.expr(e.Fun) + " " + c.exprs(e.Args) + ")"
		}
		// `make([]T, k)` has a rule of its own (Go.Surface.mkMake).
		if id, ok := e.Fun.(*ast.Ident); ok && id.Name == "make" {
			return c.makeCall(e)
		}
		fun := c.expr(e.Fun)
		if id, ok := e.Fun.(*ast.Ident); ok {
			if nw, ok := c.renames[id.Name]; ok {
				fun = "(ident " + quote(nw) + ")"
			}
		}
		// A string literal as the one argument, `errors.New("…")`, is
		// (str "…"), as Go.Surface's `CallArgs` instance for a string
		// literal reads it.
		if len(e.Args) == 1 {
			if lit, ok := e.Args[0].(*ast.BasicLit); ok && lit.Kind == token.STRING {
				return "(call " + fun + " ((str " + quote(c.strLit(lit)) + ")))"
			}
		}
		return "(call " + fun + " " + c.exprs(e.Args) + ")"
	case *ast.SelectorExpr:
		if id, isId := e.X.(*ast.Ident); isId && c.stripQual != "" && id.Name == c.stripQual {
			if !c.stripNames[e.Sel.Name] {
				c.refuse(e, "selector "+id.Name+"."+e.Sel.Name+" on the qualifier written away")
			}
			return "(ident " + quote(e.Sel.Name) + ")"
		}
		return "(sel " + c.expr(e.X) + " " + quote(e.Sel.Name) + ")"
	case *ast.IndexExpr:
		return "(index " + c.expr(e.X) + " " + c.expr(e.Index) + ")"
	case *ast.SliceExpr:
		// `s[lo:hi]` with either bound absent (nil), as
		// Go.Surface.SExpr.sliceExpr holds it; the three-index form has no
		// rule in the grammar.
		if e.Slice3 {
			c.refuse(e, "three-index slice expression")
		}
		lo, hi := "nil", "nil"
		if e.Low != nil {
			lo = c.expr(e.Low)
		}
		if e.High != nil {
			hi = c.expr(e.High)
		}
		return "(sliceexpr " + c.expr(e.X) + " " + lo + " " + hi + ")"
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
