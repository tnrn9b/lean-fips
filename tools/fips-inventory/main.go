// Command fips-inventory records, for every function in a Go source tree,
// which language constructs it uses. tools/fips-inventory/run.sh drives it
// over crypto/internal/fips140 at the version of record (go1.24.7) and
// blockers.py / report.py turn its output into the coverage figures in the
// FIPS-140 coverage roadmap.
//
// Usage: go run . <dir>   (writes JSON to stdout)
//
// This is a measurement tool. It is not part of the trusted base and nothing
// it prints is checked by the axiom gate.
package main

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

var builtins = map[string]bool{"len": true, "cap": true, "append": true, "copy": true, "make": true, "new": true,
	"panic": true, "min": true, "max": true, "clear": true, "delete": true, "print": true, "println": true,
	"recover": true, "complex": true, "real": true, "imag": true, "close": true}
var predeclTypes = map[string]bool{"bool": true, "byte": true, "rune": true, "int": true, "int8": true,
	"int16": true, "int32": true, "int64": true, "uint": true, "uint8": true, "uint16": true, "uint32": true,
	"uint64": true, "uintptr": true, "string": true, "error": true, "any": true}

type Fn struct {
	Pkg, File, Name string
	Method          bool
	Lines           int
	BuildTag        string
	Generic         bool // has type params
	NoBody          bool // asm stub / linkname decl
	F               map[string]int
	Calls           map[string]int // callee classification -> count
	PkgCalls        map[string]int // "pkg.Func" -> count
	Idents          map[string]int
}

type File struct {
	Pkg, File, BuildTag string
	Lines               int
	Types               map[string]int
	Imports             []string
}

func main() {
	root := os.Args[1]
	var fns []Fn
	var files []File
	filepath.Walk(root, func(p string, info os.FileInfo, err error) error {
		if err != nil {
			return err
		}
		if info.IsDir() && (strings.HasPrefix(info.Name(), "_") || info.Name() == "testdata") {
			return filepath.SkipDir
		}
		if info.IsDir() || !strings.HasSuffix(p, ".go") || strings.HasSuffix(p, "_test.go") {
			return nil
		}
		rel, _ := filepath.Rel(filepath.Dir(root), p)
		pkg := filepath.Dir(rel)
		fset := token.NewFileSet()
		f, err := parser.ParseFile(fset, p, nil, parser.ParseComments)
		if err != nil {
			fmt.Fprintln(os.Stderr, "parse", p, err)
			return nil
		}
		tag := ""
		for _, cg := range f.Comments {
			for _, c := range cg.List {
				if strings.HasPrefix(c.Text, "//go:build ") {
					tag = strings.TrimPrefix(c.Text, "//go:build ")
				}
			}
			if cg.Pos() > f.Package {
				break
			}
		}
		// local type names
		localTypes := map[string]bool{}
		fi := File{Pkg: pkg, File: filepath.Base(p), BuildTag: tag, Types: map[string]int{}}
		fi.Lines = fset.Position(f.End()).Line
		imports := map[string]string{} // local name -> path
		for _, im := range f.Imports {
			path := strings.Trim(im.Path.Value, `"`)
			name := filepath.Base(path)
			if im.Name != nil {
				name = im.Name.Name
			}
			imports[name] = path
			fi.Imports = append(fi.Imports, path)
		}
		for _, d := range f.Decls {
			if g, ok := d.(*ast.GenDecl); ok && g.Tok == token.TYPE {
				for _, s := range g.Specs {
					ts := s.(*ast.TypeSpec)
					localTypes[ts.Name.Name] = true
					kind := "named-other"
					switch t := ts.Type.(type) {
					case *ast.StructType:
						kind = "struct"
					case *ast.ArrayType:
						if t.Len == nil {
							kind = "named-slice"
						} else {
							kind = "named-array"
						}
					case *ast.InterfaceType:
						kind = "interface"
					case *ast.Ident:
						kind = "named-" + t.Name
					case *ast.FuncType:
						kind = "func-type"
					case *ast.MapType:
						kind = "map"
					}
					if ts.TypeParams != nil {
						kind += "+generic"
					}
					if ts.Assign.IsValid() {
						kind = "alias"
					}
					fi.Types[kind]++
				}
			}
		}
		files = append(files, fi)
		topLevel := map[*ast.ValueSpec]bool{}
		for _, d := range f.Decls {
			if g, ok := d.(*ast.GenDecl); ok && (g.Tok == token.VAR || g.Tok == token.CONST) {
				for _, sp := range g.Specs {
					topLevel[sp.(*ast.ValueSpec)] = true
				}
			}
		}
		// commentsInFunc: map func ranges
		for _, d := range f.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok {
				continue
			}
			fn := Fn{Pkg: pkg, File: filepath.Base(p), Name: fd.Name.Name, Method: fd.Recv != nil,
				BuildTag: tag, F: map[string]int{}, Calls: map[string]int{}, PkgCalls: map[string]int{}, Idents: map[string]int{}}
			if fd.Recv != nil && len(fd.Recv.List) > 0 {
				rt := fd.Recv.List[0].Type
				if st, ok := rt.(*ast.StarExpr); ok {
					rt = st.X
					fn.F["ptr-receiver"]++
				}
				if ix, ok := rt.(*ast.IndexExpr); ok {
					rt = ix.X
				}
				if id, ok := rt.(*ast.Ident); ok {
					fn.Name = id.Name + "." + fn.Name
				}
			}
			fn.Generic = fd.Type.TypeParams != nil
			if fd.Body == nil {
				fn.NoBody = true
				fn.Lines = 0
				fns = append(fns, fn)
				continue
			}
			fn.Lines = fset.Position(fd.Body.End()).Line - fset.Position(fd.Body.Pos()).Line + 1
			// comments inside body
			for _, cg := range f.Comments {
				if cg.Pos() > fd.Body.Lbrace && cg.End() < fd.Body.Rbrace {
					fn.F["comment-in-body"]++
				}
			}
			// signature features
			if fd.Type.Results != nil {
				n := 0
				for _, r := range fd.Type.Results.List {
					if len(r.Names) == 0 {
						n++
					} else {
						n += len(r.Names)
					}
					if len(r.Names) > 0 {
						fn.F["named-results"]++
					}
				}
				if n > 1 {
					fn.F["multi-return"]++
				}
			}
			for _, prm := range fd.Type.Params.List {
				classifyType(prm.Type, fn.F, "param")
			}
			if fd.Type.Results != nil {
				for _, r := range fd.Type.Results.List {
					classifyType(r.Type, fn.F, "result")
				}
			}
			skip := map[*ast.Ident]bool{}
			forPost := map[ast.Stmt]bool{}
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				switch y := n.(type) {
				case *ast.SelectorExpr:
					skip[y.Sel] = true
				case *ast.KeyValueExpr:
					if id, ok := y.Key.(*ast.Ident); ok {
						skip[id] = true
					}
				case *ast.ForStmt:
					if y.Post != nil {
						forPost[y.Post] = true
					}
				}
				return true
			})
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				switch x := n.(type) {
				case *ast.ForStmt:
					switch {
					case x.Init == nil && x.Cond == nil && x.Post == nil:
						fn.F["for-infinite"]++
					case x.Init == nil && x.Post == nil:
						fn.F["for-cond-only"]++
					default:
						fn.F["for-3clause"]++
						if !isCountedFor(x) {
							fn.F["for-3clause-noncounted"]++
						}
					}
					if len(x.Body.List) > 1 {
						fn.F["for-multi-stmt-body"]++
					}
				case *ast.RangeStmt:
					fn.F["for-range"]++
					if len(x.Body.List) > 1 {
						fn.F["for-multi-stmt-body"]++
					}
				case *ast.SwitchStmt:
					fn.F["switch"]++
				case *ast.TypeSwitchStmt:
					fn.F["type-switch"]++
				case *ast.SelectStmt:
					fn.F["select"]++
				case *ast.BranchStmt:
					fn.F["branch-"+x.Tok.String()]++
				case *ast.LabeledStmt:
					fn.F["label"]++
				case *ast.DeferStmt:
					fn.F["defer"]++
				case *ast.GoStmt:
					fn.F["go-stmt"]++
				case *ast.IfStmt:
					fn.F["if"]++
					if x.Else != nil {
						if _, ok := x.Else.(*ast.IfStmt); ok {
							fn.F["else-if"]++
						} else {
							fn.F["else"]++
						}
					}
					if x.Init != nil {
						fn.F["if-init"]++
					}
					if x.Else == nil && len(x.Body.List) == 1 {
						switch b := x.Body.List[0].(type) {
						case *ast.ReturnStmt:
							if len(b.Results) <= 1 {
								fn.F["if-return-only"]++
							} else {
								fn.F["if-general-body"]++
							}
						case *ast.ExprStmt:
							if c, ok := b.X.(*ast.CallExpr); ok {
								if id, ok := c.Fun.(*ast.Ident); ok && id.Name == "panic" {
									fn.F["if-panic-only"]++
									break
								}
							}
							fn.F["if-general-body"]++
						default:
							fn.F["if-general-body"]++
						}
					} else {
						fn.F["if-general-body"]++
					}
				case *ast.ReturnStmt:
					fn.F["return"]++
					if len(x.Results) > 1 {
						fn.F["return-multi"]++
					}
				case *ast.AssignStmt:
					if len(x.Lhs) > 1 {
						fn.F["multi-assign"]++
					}
					if x.Tok == token.DEFINE {
						fn.F["define"]++
					}
					for _, l := range x.Lhs {
						switch l.(type) {
						case *ast.SelectorExpr:
							fn.F["assign-field"]++
						case *ast.StarExpr:
							fn.F["assign-deref"]++
						case *ast.IndexExpr:
							fn.F["assign-index"]++
						}
					}
				case *ast.IncDecStmt:
					fn.F["incdec"]++
					if !forPost[x] {
						fn.F["incdec-stmt"]++
					}
				case *ast.FuncLit:
					fn.F["closure"]++
				case *ast.CompositeLit:
					fn.F["composite-lit"]++
				case *ast.SliceExpr:
					fn.F["slice-expr"]++
					if x.Slice3 {
						fn.F["slice3"]++
					}
				case *ast.StarExpr:
					fn.F["deref-or-ptrtype"]++
				case *ast.UnaryExpr:
					if x.Op == token.AND {
						fn.F["address-of"]++
					}
				case *ast.TypeAssertExpr:
					fn.F["type-assert"]++
				case *ast.BasicLit:
					if x.Kind == token.STRING {
						fn.F["string-lit"]++
					}
					if x.Kind == token.CHAR {
						fn.F["rune-lit"]++
					}
				case *ast.BinaryExpr:
					if x.Op == token.LAND || x.Op == token.LOR {
						fn.F["logical-andor"]++
					}
					if x.Op == token.AND_NOT {
						fn.F["and-not"]++
					}
					if x.Op == token.QUO {
						fn.F["op-div"]++
					}
					if x.Op == token.REM {
						fn.F["op-mod"]++
					}
				case *ast.SelectorExpr:
					if id, ok := x.X.(*ast.Ident); !ok || imports[id.Name] == "" {
						fn.F["field-or-method-select"]++
					}
				case *ast.CallExpr:
					classifyCall(x, fn, imports, localTypes)
				case *ast.Ident:
					if !skip[x] {
						if x.Obj == nil {
							fn.Idents[x.Name]++ // unresolved in this file: global from a sibling file, predeclared, or package name
						} else if vs, ok := x.Obj.Decl.(*ast.ValueSpec); ok && topLevel[vs] {
							fn.Idents[x.Name]++ // resolves to a package-level var/const in this file
						}
					}
				case *ast.DeclStmt:
					fn.F["local-decl"]++
					if g, ok := x.Decl.(*ast.GenDecl); ok {
						for _, sp := range g.Specs {
							if vs, ok := sp.(*ast.ValueSpec); ok && vs.Type != nil {
								classifyType(vs.Type, fn.F, "localvar")
								if id, ok := vs.Type.(*ast.Ident); ok {
									fn.F["localvar-type:"+id.Name]++
								}
							}
							if _, ok := sp.(*ast.ValueSpec); ok && g.Tok == token.CONST {
								fn.F["local-const"]++
							}
						}
					}
				}
				return true
			})
			fns = append(fns, fn)
		}
		return nil
	})
	sort.Slice(fns, func(i, j int) bool { return fns[i].Pkg+fns[i].Name < fns[j].Pkg+fns[j].Name })
	enc := json.NewEncoder(os.Stdout)
	enc.Encode(map[string]any{"functions": fns, "files": files})
}

func isCountedFor(x *ast.ForStmt) bool {
	// i := 0; i < E; i++   (the shape mkForCount accepts)
	as, ok := x.Init.(*ast.AssignStmt)
	if !ok || as.Tok != token.DEFINE || len(as.Lhs) != 1 {
		return false
	}
	id, ok := as.Lhs[0].(*ast.Ident)
	if !ok {
		return false
	}
	if bl, ok := as.Rhs[0].(*ast.BasicLit); !ok || bl.Value != "0" {
		return false
	}
	be, ok := x.Cond.(*ast.BinaryExpr)
	if !ok || be.Op != token.LSS {
		return false
	}
	if l, ok := be.X.(*ast.Ident); !ok || l.Name != id.Name {
		return false
	}
	pi, ok := x.Post.(*ast.IncDecStmt)
	if !ok || pi.Tok != token.INC {
		return false
	}
	if l, ok := pi.X.(*ast.Ident); !ok || l.Name != id.Name {
		return false
	}
	return true
}

func classifyType(t ast.Expr, F map[string]int, where string) {
	switch x := t.(type) {
	case *ast.Ident:
		F[where+"-type:"+x.Name]++
		if !predeclTypes[x.Name] {
			F[where+"-named-type"]++
		} else if x.Name == "string" || x.Name == "error" || x.Name == "bool" {
			F[where+"-"+x.Name]++
		}
	case *ast.ArrayType:
		if x.Len == nil {
			if id, ok := x.Elt.(*ast.Ident); ok && (id.Name == "byte" || id.Name == "uint8") {
				F[where+"-byteslice"]++
			} else {
				F[where+"-other-slice"]++
			}
		} else {
			F[where+"-array"]++
		}
	case *ast.StarExpr:
		F[where+"-pointer"]++
		classifyType(x.X, F, where+"-pointee")
	case *ast.SelectorExpr:
		F[where+"-foreign-type"]++
	case *ast.FuncType:
		F[where+"-func"]++
	case *ast.InterfaceType:
		F[where+"-interface"]++
	default:
		F[where+"-other"]++
	}
}

func classifyCall(x *ast.CallExpr, fn Fn, imports map[string]string, localTypes map[string]bool) {
	switch f := x.Fun.(type) {
	case *ast.Ident:
		switch {
		case builtins[f.Name]:
			fn.Calls["builtin:"+f.Name]++
		case predeclTypes[f.Name]:
			fn.Calls["conv:predeclared"]++
			fn.Calls["convto:"+f.Name]++
		case localTypes[f.Name]:
			fn.Calls["conv:local-type"]++
		default:
			fn.Calls["call:local-func"]++
		}
	case *ast.SelectorExpr:
		if id, ok := f.X.(*ast.Ident); ok && imports[id.Name] != "" {
			fn.Calls["call:pkg"]++
			fn.PkgCalls[imports[id.Name]+"."+f.Sel.Name]++
		} else {
			fn.Calls["call:method"]++
		}
	case *ast.ArrayType:
		fn.Calls["conv:slice-or-array-type"]++
	case *ast.ParenExpr, *ast.StarExpr:
		fn.Calls["conv:paren-or-ptr"]++
	case *ast.IndexExpr, *ast.IndexListExpr:
		fn.Calls["call:generic-instantiation"]++
	case *ast.FuncLit:
		fn.Calls["call:immediate-closure"]++
	default:
		fn.Calls[fmt.Sprintf("call:other-%T", f)]++
	}
}
