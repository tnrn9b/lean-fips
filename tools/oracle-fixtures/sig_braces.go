package fixtures

// Braces inside the signature: the body is the brace after the result type.
func f(h func() hash.Hash, x interface{}) struct{ a int } { return struct{ a int }{} }
