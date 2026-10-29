// Command go-oracle is a test and CI oracle: Go's own parser reporting where
// every function body is, to be compared byte-for-byte with the normalizer's
// scanner (tools/goscan.py). It never produces a derived definition.
//
//	go-oracle bodies FILE...
//
// prints one line for every top-level function WITH A BODY in each FILE,
// files sorted by name (bytewise), functions by `func` offset:
//
//	<file>\t<func_offset>\t<recv>\t<name>\t<body_start>\t<body_end>
//
//   - <file> is the argument exactly as given.
//   - Every offset is a UTF-8 BYTE offset from the start of the file (what
//     go/token reports), never a code-point index.
//   - <func_offset> is the offset of the `func` keyword.
//   - <body_start> is the offset just past the body's `{`; <body_end> is the
//     offset of the matching `}`. The body is src[body_start:body_end].
//   - <recv> is the receiver's base type name with `*`, parentheses and type
//     arguments removed (`Point` for `(p *Point[P])`), or `-` for a plain
//     function.
//   - Bodyless declarations (assembly-backed, //go:linkname stubs) print
//     nothing.
//
// This is exactly what tools/goscan.py's find_functions yields as
// FuncDecl(func_offset, recv, name, body_start, body_end).
//
// Refuse loudly: a file that does not parse, or a receiver this program does
// not understand, exits 1 naming the file; nothing is skipped.
package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"sort"
)

func main() {
	if len(os.Args) < 3 || os.Args[1] != "bodies" {
		fmt.Fprintln(os.Stderr, "usage: go-oracle bodies FILE...")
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
