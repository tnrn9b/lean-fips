package fixtures

// Bodyless declarations: assembly-backed or linkname stubs. Only h has a body.

//go:linkname fatal runtime.fatal
func fatal(string)

func g(p []byte)

func h() int { return 1 }
