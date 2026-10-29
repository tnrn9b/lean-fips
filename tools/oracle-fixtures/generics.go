package fixtures

// A method on a generic type records the base type; a generic function has no receiver.
func (p *Point[P]) Add(q *Point[P]) *Point[P] { return p }

func New[H any](h func() H) H { return h() }
