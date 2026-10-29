//go:build ignore

package main

import (
	"bufio"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"
)

func main() {
	root := os.Args[1]
	f, _ := os.Open(os.Args[2])
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		rel := strings.TrimSpace(sc.Text())
		if rel == "" {
			continue
		}
		p := filepath.Join(root, rel)
		fset := token.NewFileSet()
		af, err := parser.ParseFile(fset, p, nil, 0)
		if err != nil {
			continue
		}
		for _, d := range af.Decls {
			g, ok := d.(*ast.GenDecl)
			if !ok || (g.Tok != token.VAR && g.Tok != token.CONST) {
				continue
			}
			for _, s := range g.Specs {
				vs := s.(*ast.ValueSpec)
				lines := fset.Position(vs.End()).Line - fset.Position(vs.Pos()).Line + 1
				kind := "scalar"
				for _, v := range vs.Values {
					switch x := v.(type) {
					case *ast.CompositeLit:
						kind = "table"
					case *ast.CallExpr:
						kind = "call-initialised"
						_ = x
					case *ast.FuncLit:
						kind = "func-value"
					}
				}
				if vs.Values == nil && vs.Type != nil {
					kind = "zero-valued"
				}
				for _, n := range vs.Names {
					fmt.Printf("%s\t%s\t%s\t%s\t%d\n", filepath.Dir(rel), g.Tok, kind, n.Name, lines)
				}
			}
		}
	}
}
