"""Map each function to what the embedding lacks for it, in two separate senses.

Reads purego.json (the scanner's per-function output, restricted to the purego
file set) and globals.tsv (package-level declarations) from the working
directory, and exposes:

* R: a list of (function, set of missing CATEGORIES). The categories are the
  roadmap's: each names a language feature the evaluated fragment
  (GoFips140Lean/Go/Syntax.lean and Go/Semantics.lean) gives no meaning to
  yet. report.py computes the phase sets from them, and with them the Phase 1
  set (tools/phase1-set.tsv, which CI compares with what this computes on
  go1.24.7). A function whose set is empty fits the evaluated fragment: the
  nine functions Phase 1 started from.
* PARSE: a list of (function, set of PARSE GAPS): the body constructs the `go`
  grammar (GoFips140Lean/Go/Grammar.lean) has no rule for. A function whose
  set is empty "fits today" in the grammar's sense: its body parses into the
  surface tree.

THE CATEGORY RULES describe the evaluated fragment as it stood when the
roadmap was written: seven integer types plus []byte; arithmetic and bitwise
operators without / % && ||; `if c { return e }` and one fixed panic; a counted
`for`; no calls beyond len, min and seven conversions. Phase 1 widened
the grammar, not the evaluated fragment, so these rules change only where a
category no longer applies: a counted `for` body may now hold any number of
statements (`blockBody`), so `for-multi-stmt-body` is no longer a CONTROL-FLOW
trigger. Removing it moved no function between phases on go1.24.7 (the
Phase 1 set is unchanged at 323).

THE PARSE GAPS (`PARSE_GAP_FEATURES`, `parse_gaps`) are a HAND-KEPT COPY of
the grammar's reach, as it stands. The grammar parses: calls of any arity,
including zero; selectors; index; every unary and binary operator, including
`/ % && ||` and `&^`; `&e` and `*e`; composite literals (named, `[N]T`, `[]T`,
generic and elided types; positional, keyed and trailing-comma elements);
assignment and `:=` with any number of targets; compound assignment; `x++` and
`x--`; call statements; `var` with a type, a name list and values; `if c {
return e... }` and `ConstantTimeCopy`'s one panic; the counted `for` with any
number of statements; `return` with any number of results; the `range` loops
`for k, v := range e` and `for k := range e`; slicing `s[lo:hi]`; `break` and
`continue`; and local `const x = e`. With the SHA-384/512 run it also parses
the general `if` with any body, `else` and `else if`; `switch` with a tag,
case lists and `default`; the condition loop `for c { … }`; `panic("msg")` as
a statement; and the spread call `f(a, xs...)` (so `append(s, xs...)`). It has
no rule for an `if` or `switch` init statement, a tagless or type `switch`,
`fallthrough`, `select`, `for { }`, any other `for` form, labelled statements,
`goto`, `defer`, `go`, closures, string and rune literals (but panic
messages), type assertions, a type as a call argument (so `make([]byte, n)`
and `[]byte(s)`), or an identifier that is a Lean keyword (`unsafe`). The
grammar is the authority; update this copy when it grows. The scanner does not
tell the `range` forms apart, so every `range` loop counts as parsing, `for
range e` included, which has no rule.

The copy is an approximation from the scanner's per-function features, not a
parse. The measurement below predates the SHA-384/512 run and the removal of
`range`, slicing, `break`/`continue` and local `const` from the copy, so its
figures describe an older copy. Measured on go1.24.7 against the real grammar
(every purego body normalized by tools/normalize-go.py and given to
`fromExternal go`): 407 of 800 bodies parsed, and the copy agreed on 757 of
800. It counted 21 bodies as parsing that do not (mostly a `var x [N]T` whose
length is a named constant, which the grammar refuses and the scanner does not
distinguish), and 22 as not parsing that do (mostly `if c { return a, b }` and
a `for` whose post or bound is not the counted shape, which the scanner files
as `if-general-body` and `for-3clause-noncounted`). Every Phase 1 function
parses and has no gap.

Run directly to print the fits, the category counts and a greedy ordering.
"""
import json, collections
P=json.load(open('purego.json'))
SUP_SCALAR={'byte','uint8','uint32','uint64','int32','int64','int'}
import collections as _c
GLOB=_c.defaultdict(dict)
for _l in open('globals.tsv'):
    _p,_tok,_k,_n,_ln=_l.rstrip('\n').split('\t'); GLOB[_p][_n]=_tok
INTRINSIC_PKGS={'math/bits','crypto/internal/fips140deps/byteorder'}
def cats(f):
    F=f['F']; C=f['Calls']; B=set()
    # 1 calls to other Go functions (same pkg or other fips/stdlib pkgs that are real Go code)
    if C.get('call:local-func'): B.add('CALLS')
    for k in f['PkgCalls']:
        pkg=k.rsplit('.',1)[0]
        if pkg in INTRINSIC_PKGS: B.add('INTRINSICS')
        elif pkg in ('errors','strconv','strings'): B.add('ERRORS+STRINGS')
        elif pkg=='unsafe': B.add('UNSAFE')
        elif pkg in ('crypto/internal/fips140',): B.add('FIPS-SERVICE-HOOKS')
        elif pkg in ('crypto/internal/fips140/drbg','crypto/internal/sysrand','crypto/internal/entropy','crypto/internal/randutil','io','crypto/internal/fips140deps/godebug'): B.add('RANDOMNESS+IO')
        else: B.add('CALLS')
    # 2 structs, fields, methods
    if f['Method'] or C.get('call:method') or F.get('field-or-method-select') or F.get('assign-field') \
       or any(k.endswith('named-type') for k in F) or C.get('conv:local-type') or F.get('param-foreign-type') or F.get('result-foreign-type'):
        B.add('STRUCTS+METHODS')
    # 3 pointers
    if F.get('ptr-receiver') or F.get('address-of') or F.get('deref-or-ptrtype') or F.get('param-pointer') or F.get('result-pointer') or F.get('assign-deref') or C.get('builtin:new'):
        B.add('POINTERS')
    # 4 fixed arrays & composite literals
    if any(k.endswith('array') and k.split('-')[0] in ('param','result','localvar') for k in F) or F.get('param-array') or F.get('result-array') or F.get('localvar-array') or F.get('composite-lit') or C.get('conv:slice-or-array-type'):
        B.add('ARRAYS+LITERALS')
    # 5 slicing & slice builtins
    if F.get('slice-expr') or any(C.get('builtin:'+b) for b in ('append','copy','make','cap','clear')) \
       or F.get('param-other-slice') or F.get('result-other-slice') or F.get('localvar-other-slice') or F.get('result-byteslice') or F.get('localvar-byteslice'):
        B.add('SLICING+BUILTINS')
    # 6 control flow beyond today's (a multi-statement counted-for body is not:
    #   Phase 1 parses it, and it adds no control flow)
    if any(F.get(k) for k in ('else','else-if','if-init','if-general-body','switch','for-range','for-cond-only','for-infinite',
                              'for-3clause-noncounted','branch-break','branch-continue','branch-goto','label')):
        B.add('CONTROL-FLOW')
    # 7 multi-value
    if F.get('multi-assign') or F.get('multi-return') or F.get('return-multi') or F.get('named-results'):
        B.add('MULTI-VALUE')
    # 8 errors / strings (string literals beyond the one fixed panic message, error types)
    if F.get('string-lit') or F.get('param-error') or F.get('result-error') or F.get('param-string') or F.get('result-string') or F.get('rune-lit'):
        B.add('ERRORS+STRINGS')
    # 9 scalar ops & types not in the fragment
    unsup_types=set()
    for k in list(F)+list(C):
        for pre in ('param-type:','result-type:','localvar-type:','convto:'):
            if k.startswith(pre):
                t=k[len(pre):]
                if t not in SUP_SCALAR and t in {'bool','uint','uint16','int8','int16','uintptr','rune','string','error','any'}:
                    unsup_types.add(t)
    if F.get('incdec-stmt') or F.get('op-div') or F.get('op-mod') or F.get('logical-andor') or (unsup_types-{'string','error','any'}):
        B.add('SCALARS+OPS')
    # 9b package-level vars / tables / named constants
    g=GLOB.get(f['Pkg'],{})
    if any(n in g and n!='_' for n in f.get('Idents',{})): B.add('GLOBALS')
    # 10 comments in bodies (normalizer refusal)
    if F.get('comment-in-body'): B.add('COMMENTS-IN-BODY')
    # 11 abstraction
    if F.get('closure') or f['Generic'] or C.get('call:generic-instantiation') or F.get('type-assert') or F.get('type-switch') \
       or F.get('defer') or F.get('param-func') or F.get('param-interface') or F.get('result-interface') or F.get('result-func') or C.get('call:immediate-closure'):
        B.add('ABSTRACTION')
    return B
R=[(f,cats(f)) for f in P]

# The grammar's reach: see "THE PARSE GAPS" in the module docstring.
# `for-range`, `slice-expr`, `local-const` and `break`/`continue` parse since
# Phase 1; `else`, `else-if`, `if-general-body`, `switch` and `for-cond-only`
# since the SHA-384/512 run. None of them is a gap. Of the branches only
# `goto` and `fallthrough` have no rule.
PARSE_GAP_FEATURES={'if-init','type-switch','select',
                    'for-infinite','for-3clause-noncounted','label',
                    'defer','go-stmt','closure','rune-lit','type-assert',
                    'branch-goto','branch-fallthrough'}
PARSE_GAP_CALLS={'conv:slice-or-array-type','call:immediate-closure','builtin:make'}
def parse_gaps(f):
    F=f['F']; C=f['Calls']; G=set()
    G|={k for k in F if k in PARSE_GAP_FEATURES}
    G|={k for k in C if k in PARSE_GAP_CALLS}
    # The one panic rule takes ConstantTimeCopy's message only; no other
    # string literal and no other panic parses.
    if not (f['Pkg']=='fips140/subtle' and f['Name']=='ConstantTimeCopy'):
        G|={k for k in ('string-lit','if-panic-only') if F.get(k)}
    # `unsafe` is a Lean keyword, so `unsafe.Pointer(...)` does not tokenize.
    if any(k.startswith('unsafe.') for k in f['PkgCalls']): G.add('lean-keyword:unsafe')
    return G
PARSE=[(f,parse_gaps(f)) for f in P]

if __name__=='__main__':
    fit=[f for f,b in R if not b]
    parses=[f for f,g in PARSE if not g]
    print(f"functions: {len(R)}   fit the evaluated fragment: {len(fit)}   fit today (parse): {len(parses)}")
    for f in fit: print("   fits the evaluated fragment:", f['Pkg'], f['Name'], f"({f['Lines']} lines)")
    print("\n=== parse gaps: functions blocked by each ===")
    for g,n in collections.Counter(g for _,gs in PARSE for g in gs).most_common(): print(f"{n:4}  {g}")
    freq=collections.Counter(c for _,b in R for c in b)
    print("\n=== functions needing each category (any order) ===")
    for c,n in freq.most_common(): print(f"{n:4} ({100*n/len(R):4.1f}%)  {c}")
    print("\n=== number of categories blocking each function ===")
    k=collections.Counter(len(b) for _,b in R)
    for n in sorted(k): print(f"  {n} categories: {k[n]} functions")
    # greedy unlock ordering
    print("\n=== greedy ordering: add the category that unlocks the most functions next ===")
    have=set(); done=set(i for i,(f,b) in enumerate(R) if not b)
    allc=set(freq)
    while allc-have:
        best=None
        for c in allc-have:
            n=sum(1 for i,(f,b) in enumerate(R) if i not in done and b<=have|{c})
            lines=sum(f['Lines'] for i,(f,b) in enumerate(R) if i not in done and b<=have|{c})
            if best is None or (n,lines)>(best[1],best[2]): best=(c,n,lines)
        have.add(best[0])
        newly=[i for i,(f,b) in enumerate(R) if i not in done and b<=have]
        done|=set(newly)
        cum=len(done); cumlines=sum(R[i][0]['Lines'] for i in done)
        print(f"  +{best[0]:20} unlocks {len(newly):4} fns   cumulative {cum:4}/{len(R)} ({100*cum/len(R):4.1f}%)  lines {cumlines}/{sum(f['Lines'] for f,_ in R)}")
