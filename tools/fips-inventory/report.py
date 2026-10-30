"""Reproduce the coverage figures in the FIPS-140 coverage roadmap.

Run from the directory run.sh writes into (it holds purego.json and
globals.tsv). Phases are cumulative sets of categories; a function is
representable after a phase when every category it lacks is in the set.

Counting rule, stated in the roadmap: the init() functions that register a FIPS
self-test (they call fips140.CAST or fips140.PCT) become representable at
Phase 2, where self-test registration is modelled as its own construct.
"""
import collections, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from blockers import R, PARSE

PHASES = [
    ("1", {"COMMENTS-IN-BODY", "POINTERS", "STRUCTS+METHODS", "CALLS", "INTRINSICS",
           "MULTI-VALUE", "ARRAYS+LITERALS", "SCALARS+OPS", "GLOBALS"}),
    ("2", {"SLICING+BUILTINS", "CONTROL-FLOW", "ERRORS+STRINGS", "FIPS-SERVICE-HOOKS"}),
    ("3", {"ABSTRACTION", "RANDOMNESS+IO"}),
    ("4", {"UNSAFE"}),
]

def selftest(f):
    return f["Name"] == "init" and any(
        k in f["PkgCalls"] for k in ("crypto/internal/fips140.CAST", "crypto/internal/fips140.PCT"))

def phase_sets():
    """The cumulative function set after each phase: [(phase, indices into R)]."""
    out = []
    have = set(); done = set(i for i, (f, b) in enumerate(R) if not b)
    for ph, cs in PHASES:
        have |= cs
        done |= {i for i, (f, b) in enumerate(R)
                 if i not in done and (b <= have or (selftest(f) and ph >= "2"))}
        out.append((ph, set(done)))
    return out

def phase1_lines():
    """`--phase1-set`: one line per Phase 1 function,
    `<file path below crypto/internal/>\t<receiver or ->\t<name>`, sorted."""
    ph, idx = phase_sets()[0]
    assert ph == "1"
    lines = []
    for i in idx:
        f = R[i][0]
        recv, _, name = f["Name"].rpartition(".")
        lines.append("%s/%s\t%s\t%s" % (f["Pkg"], f["File"], recv or "-", name))
    if len(set(lines)) != len(lines):
        dup = sorted({l for l in lines if lines.count(l) > 1})
        sys.exit("report.py: --phase1-set: a function occurs twice: %s" % ", ".join(dup))
    return sorted(lines)

def short(p):
    return p.replace("fips140/", "") or "fips140"

def main():
    totf = len(R); totl = sum(f["Lines"] for f, _ in R)
    fit = [f for f, b in R if not b]
    parses = [f for f, g in PARSE if not g]
    print(f"in scope: {totf} functions, {totl} body lines")
    print(f"fit the evaluated fragment: {len(fit)} functions, {sum(f['Lines'] for f in fit)} lines")
    for f in fit:
        print(f"  {short(f['Pkg'])}.{f['Name']}")
    print(f"fit today (the body parses; blockers.py's copy of the grammar): "
          f"{len(parses)} functions, {sum(f['Lines'] for f in parses)} lines")
    print("\nfunctions needing each category:")
    freq = collections.Counter(c for _, b in R for c in b)
    for c, n in freq.most_common():
        print(f"  {n:4} ({100*n/totf:4.1f}%)  {c}")
    print("\ncumulative coverage by phase:")
    prev = set(i for i, (f, b) in enumerate(R) if not b)
    for ph, done in phase_sets():
        new = done - prev
        prev = done
        cl = sum(R[i][0]["Lines"] for i in done)
        print(f"  Phase {ph}: +{len(new):3}  {len(done):3} functions ({100*len(done)/totf:4.1f}%), "
              f"{cl:5} lines ({100*cl/totl:4.1f}%)")
    print("\npackage complete in phase (self-test init() modelled from Phase 2):")
    pk = collections.defaultdict(list)
    for f, b in R:
        pk[short(f["Pkg"])].append((f, b))
    for p, L in sorted(pk.items(), key=lambda kv: -sum(f["Lines"] for f, _ in kv[1])):
        have = set(); comp = None
        for ph, cs in PHASES:
            have |= cs
            if comp is None and all(b <= have for f, b in L if not (selftest(f) and ph >= "2")):
                comp = ph
        print(f"  {p:20} {len(L):4} fns {sum(f['Lines'] for f, _ in L):6} lines  "
              f"fit {sum(1 for _, b in L if not b)}  complete in {comp}")

if __name__ == "__main__":
    if sys.argv[1:] == ["--phase1-set"]:
        sys.stdout.write("".join(l + "\n" for l in phase1_lines()))
    elif sys.argv[1:]:
        sys.exit("usage: report.py [--phase1-set]")
    else:
        main()
