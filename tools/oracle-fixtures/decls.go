package fixtures

// Declaration fixtures for `tools/oracle-check.sh asts` (asts-fixtures.json):
// embedded fields two levels deep and a parenthesized list of unnamed
// results.

type inner struct {
	rounds int
	enc    [8]uint32
}

type mid struct {
	inner
}

type Outer struct {
	mid
	n int
}

func newOuter(n int) (*Outer, error) { return nil, nil }

func pair() (int, []byte, *Outer) { return 0, nil, nil }
