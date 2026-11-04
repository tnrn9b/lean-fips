#!/usr/bin/env python3
"""Generate the primality and no-root certificates of the four NIST primes.

GoFips140Lean/Gate/Group.lean proves, for each of P-224, P-256, P-384 and
P-521, that p is prime and that x^3 - 3x + b has no root mod p, by checking
a certificate in the kernel (`checkPrime_sound` of Spec/Pocklington.lean,
`checkNoRoot_sound` of Spec/NoRoot.lean). The certificates are written by
this script into GoFips140Lean/Generated/Certs.lean. Nothing here is
trusted: a wrong certificate is rejected by the kernel check.

The data, one file per curve, tools/certs/<curve>.json:

    {"curve": "p256", "p": "0x...", "b": "0x...", "how": "...",
     "factors": {"<n>": [[q, k], ...], ...}}

p and b are the constants of `c224` ... `c521` in GoFips140Lean/Spec/Curve.lean
(checked against that file). `factors` maps p and every number whose
primality the certificate needs to a fully factored part F = prod q^k of
n - 1 with F * F > n. Each q >= 2^16 must itself be a key; each q < 2^16 is
shown prime by trial division (`.small q`).

The modes:

    tools/gen-certs.py --factor [CURVE ...]  # factor each p - 1, recursively,
                                             # and write tools/certs/<curve>.json
    tools/gen-certs.py --emit                # write Certs.lean from the JSON
    tools/gen-certs.py --check               # recheck every certificate; fail if
                                             # Certs.lean is not what --emit writes

`--factor` is offline only: trial division and Pollard's rho (Brent's
variant) in pure Python, with a time limit per curve (`--minutes`, default
20). It needs only F * F > n, so it stops adding prime factors of n - 1 once
the product is large enough, and recurses on each one >= 2^16 it uses.
It will not overwrite a JSON whose "how" was recorded by hand (one not starting
with this tool's own string) unless `--force` is given; that curve is skipped.

`--emit` is deterministic. For each `.pock n a fs` it chooses the least
witness a >= 2 meeting every Pocklington condition. For each curve's
`RootCert` it computes g = x^p mod f for f = x^3 - 3x + b and h = g - x, and
runs the extended Euclidean algorithm on (f, h) over F_p: A·f + B·h = c with
A = a1·x + a0, B = b2·x^2 + b1·x + b0 and c a non-zero constant (the
multiplier of f is A, the multiplier of h is B, as `checkNoRoot` reads them).

`--check` recomputes, in Python and from the JSON alone, every condition the
kernel checks (each Pocklington condition of each node; the five
coefficients of A·f + B·h = c and c != 0 mod p), checks p and b against
Spec/Curve.lean, and fails if Certs.lean differs from what `--emit` writes.
"""

import argparse
import json
import math
import os
import random
import re
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CURVE_FILE = "GoFips140Lean/Spec/Curve.lean"
CERT_DIR = "tools/certs"
OUT = "GoFips140Lean/Generated/Certs.lean"
CURVES = ["p224", "p256", "p384", "p521"]
NAMES = {"p224": "P-224", "p256": "P-256", "p384": "P-384", "p521": "P-521"}
SMALL = 1 << 16


def die(msg):
    sys.exit("gen-certs: " + msg)


# --- the curve constants, from Spec/Curve.lean -------------------------------

def curve_constants():
    text = open(os.path.join(ROOT, CURVE_FILE), encoding="utf-8").read()
    out = {}
    for c in CURVES:
        m = re.search(r"def c%s : Curve where\n(.*?)\n  pos :=" % c[1:], text, re.S)
        if not m:
            die("no `def c%s : Curve` in %s" % (c[1:], CURVE_FILE))
        body = m.group(1)
        p = re.search(r"^  p := (0x[0-9a-fA-F]+)$", body, re.M)
        b = re.search(r"^  b := (0x[0-9a-fA-F]+)$", body, re.M)
        if not (p and b):
            die("c%s in %s: p or b is not a hex literal" % (c[1:], CURVE_FILE))
        out[c] = (int(p.group(1), 16), int(b.group(1), 16))
    return out


# --- number theory ------------------------------------------------------------

def small_primes(bound):
    s = bytearray([1]) * (bound + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(bound) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(bound + 1) if s[i]]


PRIMES = small_primes(200000)


def check_small(n):
    """`checkSmall` of Spec/Pocklington.lean: 2 <= n < 2^16, trial division."""
    if not (2 <= n < SMALL):
        return False
    d = 2
    for _ in range(256):
        if n < d * d:
            return True
        if n % d == 0:
            return False
        d += 1
    return False


def probable_prime(n):
    if n < 2:
        return False
    for q in PRIMES[:50]:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in PRIMES[:24]:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


class Timeout(Exception):
    pass


def rho(n, deadline):
    """A non-trivial factor of the composite n (Brent's variant)."""
    if n % 2 == 0:
        return 2
    rng = random.Random(n)
    while True:
        y, c, m = rng.randrange(1, n), rng.randrange(1, n), 256
        g = r = q = 1
        while g == 1:
            x = y
            for i in range(r):
                if i % 65536 == 0 and time.time() > deadline:
                    raise Timeout()
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                if time.time() > deadline:
                    raise Timeout()
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = math.gcd(q, n)
                k += m
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
        if g != n:
            return g


def factor(m, deadline, found=None):
    """Prime factors of m found before the deadline, as {q: k}; an
    unfactored composite part is left out."""
    found = {} if found is None else found
    for q in PRIMES:
        if m % q == 0:
            while m % q == 0:
                found[q] = found.get(q, 0) + 1
                m //= q
        if q * q > m:
            break
    stack = [m] if m > 1 else []
    while stack:
        r = stack.pop()
        if probable_prime(r):
            found[r] = found.get(r, 0) + 1
            continue
        try:
            d = rho(r, deadline)
        except Timeout:
            continue
        stack += [d, r // d]
    return found


def prove(n, deadline, table, depth=0):
    """Fill `table` with factor lists that make n provably prime."""
    if n < SMALL:
        if not check_small(n):
            die("%d is not a small prime" % n)
        return
    if str(n) in table:
        return
    fs = factor(n - 1, deadline)
    use, F = [], 1
    for q in sorted(fs):
        if F * F > n:
            break
        if q >= SMALL:
            try:
                prove(q, deadline, table, depth + 1)
            except Timeout:
                continue
        use.append([q, fs[q]])
        F *= q ** fs[q]
    if F * F <= n:
        if time.time() > deadline:
            raise Timeout()
        die("could not factor enough of %d - 1" % n)
    table[str(n)] = use
    print("gen-certs: %s%d bits: %s" % ("  " * depth, n.bit_length(),
          " ".join("%d^%d" % (q, k) if k > 1 else str(q) for q, k in use)))


# --- Pocklington certificates -------------------------------------------------

def witness(n, qs):
    for a in range(2, 10000):
        if pow(a, n - 1, n) != 1:
            continue
        if all(math.gcd(pow(a, (n - 1) // q, n) + n - 1, n) == 1 for q in qs):
            return a
    die("no witness below 10000 for %d" % n)


def build(n, table):
    """The certificate of n: ("small", n) or ("pock", n, a, [(q, k, cert)])."""
    if n < SMALL:
        return ("small", n)
    if str(n) not in table:
        die("%d >= 2^16 needs a factor list" % n)
    fs = table[str(n)]
    a = witness(n, [q for q, _ in fs])
    return ("pock", n, a, [(q, k, build(q, table)) for q, k in fs])


def cert_n(c):
    return c[1]


def check_prime(c):
    """`checkPrime` of Spec/Pocklington.lean, in Python."""
    if c[0] == "small":
        return check_small(c[1])
    _, n, a, fs = c
    F = 1
    for q, k, sub in fs:
        if not (check_prime(sub) and cert_n(sub) == q):
            return False
        if math.gcd(pow(a, (n - 1) // q, n) + n - 1, n) != 1:
            return False
        F *= q ** k
    return 2 <= n and (n - 1) % F == 0 and n < F * F and pow(a, n - 1, n) == 1


def depth(c):
    return 0 if c[0] == "small" else 1 + max(depth(s) for _, _, s in c[3])


# --- no-root certificates -----------------------------------------------------

def trim(u):
    while u and u[-1] == 0:
        u = u[:-1]
    return u


def pmul(u, v, p):
    if not u or not v:
        return []
    r = [0] * (len(u) + len(v) - 1)
    for i, x in enumerate(u):
        for j, y in enumerate(v):
            r[i + j] = (r[i + j] + x * y) % p
    return trim(r)


def padd(u, v, p):
    n = max(len(u), len(v))
    u, v = u + [0] * (n - len(u)), v + [0] * (n - len(v))
    return trim([(x + y) % p for x, y in zip(u, v)])


def psub(u, v, p):
    return padd(u, [(-y) % p for y in v], p)


def pdivmod(u, v, p):
    u, v = trim(u[:]), trim(v)
    inv = pow(v[-1], p - 2, p)
    q = [0] * max(len(u) - len(v) + 1, 1)
    while len(u) >= len(v):
        d = len(u) - len(v)
        t = u[-1] * inv % p
        q[d] = t
        u = psub(u, [0] * d + [t * y % p for y in v], p)
    return trim(q), u


def xpow_mod_f(p, b):
    """g = x^p mod f, f = x^3 - 3x + b, as [g0, g1, g2]."""
    f = [b % p, (p - 3) % p, 0, 1]
    res, base, e = [1], [0, 1], p
    while e:
        if e & 1:
            res = pdivmod(pmul(res, base, p), f, p)[1]
        base = pdivmod(pmul(base, base, p), f, p)[1]
        e >>= 1
    return (res + [0, 0, 0])[:3]


def root_cert(p, b):
    """(a0, a1, b0, b1, b2, c) with A·f + B·h = c, c != 0 mod p."""
    f = trim([b % p, (p - 3) % p, 0, 1])
    g = xpow_mod_f(p, b)
    h = trim([g[0], (g[1] - 1) % p, g[2]])
    r0, r1, s0, s1, t0, t1 = f, h, [1], [], [], [1]
    while len(r1) > 1:
        q, r = pdivmod(r0, r1, p)
        r0, r1 = r1, r
        s0, s1 = s1, psub(s0, pmul(q, s1, p), p)
        t0, t1 = t1, psub(t0, pmul(q, t1, p), p)
    if not r1:
        die("x^3 - 3x + %d has a root mod %d" % (b, p))
    A, B = (s1 + [0, 0])[:2], (t1 + [0, 0, 0])[:3]
    if len(trim(s1)) > 2 or len(trim(t1)) > 3:
        die("Bezout coefficients of unexpected degree")
    return (A[0], A[1], B[0], B[1], B[2], r1[0])


def check_root(p, b, rc):
    """`checkNoRoot` of Spec/NoRoot.lean, as a polynomial identity."""
    a0, a1, b0, b1, b2, c = rc
    f = [b % p, (p - 3) % p, 0, 1]
    g = xpow_mod_f(p, b)
    h = [g[0], (g[1] - 1) % p, g[2]]
    lhs = padd(pmul(trim([a0 % p, a1 % p]), trim(f), p),
               pmul(trim([b0 % p, b1 % p, b2 % p]), trim(h), p), p)
    return c % p != 0 and lhs == trim([c % p])


# --- the JSON -----------------------------------------------------------------

def load(curve, consts):
    path = os.path.join(ROOT, CERT_DIR, curve + ".json")
    if not os.path.exists(path):
        die("%s is missing; run tools/gen-certs.py --factor %s" % (path, curve))
    d = json.load(open(path, encoding="utf-8"))
    p, b = int(d["p"], 16), int(d["b"], 16)
    if d.get("curve") != curve or (p, b) != consts[curve]:
        die("%s/%s.json: curve, p or b is not c%s of %s" % (CERT_DIR, curve, curve[1:], CURVE_FILE))
    return p, b, d["factors"]


def dump(curve, p, b, how, table):
    """Write tools/certs/<curve>.json, one factor list per line, smallest n first."""
    rows = ["  %s: %s" % (json.dumps(k), json.dumps(table[k]))
            for k in sorted(table, key=int)]
    text = ('{\n "curve": %s,\n "p": %s,\n "b": %s,\n "how": %s,\n "factors": {\n%s\n }\n}\n'
            % (json.dumps(curve), json.dumps(hex(p)), json.dumps(hex(b)), json.dumps(how),
               ",\n".join(rows)))
    with open(os.path.join(ROOT, CERT_DIR, curve + ".json"), "w", encoding="utf-8") as f:
        f.write(text)


# --- Lean ----------------------------------------------------------------------

HEADER = '''/-
  AUTO-GENERATED by tools/gen-certs.py from tools/certs/*.json — do not
  edit by hand.

  For each NIST prime p (P-224, P-256, P-384, P-521): a Pocklington
  certificate that p is prime (`PrimeCert`, Spec/Pocklington.lean) and a
  certificate that x^3 - 3x + b has no root mod p (`RootCert`,
  Spec/NoRoot.lean: A·f + B·h = c with A = a1·x + a0 the multiplier of
  f = x^3 - 3x + b, B = b2·x^2 + b1·x + b0 the multiplier of h = x^p mod f - x,
  and c a non-zero constant). Nothing here is trusted: GoFips140Lean/Gate/
  Group.lean checks each certificate in the kernel.

  The factors of each n - 1 are the JSON's; the witnesses and the Bezout
  coefficients are computed by `--emit`. `tools/gen-certs.py --check`
  recomputes every condition from the JSON and fails if this file is not
  what `--emit` writes now.
-/
import GoFips140Lean.Spec.Pocklington
import GoFips140Lean.Spec.NoRoot

set_option autoImplicit false

namespace Go.Generated.Certs

open Go.Spec

'''


def lean_cert(c, ind):
    if c[0] == "small":
        return ".small %d" % c[1]
    _, n, a, fs = c
    pad = " " * (ind + 2)
    items = []
    for q, k, sub in fs:
        s = lean_cert(sub, ind + 4)
        if sub[0] == "small":
            items.append("(%d, %d, %s)" % (q, k, s))
        else:
            items.append("(%d, %d,\n%s  %s)" % (q, k, pad, s))
    return ".pock %d %d\n%s[%s]" % (n, a, pad, (",\n" + pad + " ").join(items))


def render(consts):
    out = HEADER
    for curve in CURVES:
        p, b, table = load(curve, consts)
        c = build(p, table)
        rc = root_cert(p, b)
        out += "/-- %s: p is prime (Pocklington, certificate depth %d). -/\n" % (NAMES[curve], depth(c))
        out += "def %sPrime : PrimeCert :=\n  %s\n\n" % (curve, lean_cert(c, 2))
        out += "/-- %s: x^3 - 3x + b has no root mod p. -/\n" % NAMES[curve]
        out += ("def %sRoot : RootCert :=\n  { a0 := %d,\n    a1 := %d,\n    b0 := %d,\n"
                "    b1 := %d,\n    b2 := %d,\n    c := %d }\n\n") % ((curve,) + rc)
    out += "end Go.Generated.Certs\n"
    return out


# --- modes ---------------------------------------------------------------------

HOW = "tools/gen-certs.py --factor (trial division and Pollard rho)"


def do_factor(curves, minutes, consts, force=False):
    os.makedirs(os.path.join(ROOT, CERT_DIR), exist_ok=True)
    for curve in curves:
        p, b = consts[curve]
        path = os.path.join(ROOT, CERT_DIR, curve + ".json")
        if os.path.exists(path) and not force:
            with open(path, encoding="utf-8") as f:
                old_how = json.load(f).get("how", "")
            if not old_how.startswith("tools/gen-certs.py --factor"):
                print("gen-certs: %s.json was recorded by hand (how: %s); "
                      "pass --force to overwrite; skipping %s"
                      % (curve, old_how[:60] + "...", curve))
                continue
        print("gen-certs: factoring for %s" % NAMES[curve])
        t0 = time.time()
        table = {}
        try:
            prove(p, t0 + 60 * minutes, table)
        except Timeout:
            die("%s: time limit reached; record published factors of p - 1 by hand" % curve)
        dump(curve, p, b, HOW, table)
        print("gen-certs: wrote %s/%s.json (%.1f s)" % (CERT_DIR, curve, time.time() - t0))


def do_check(consts):
    bad = []
    for curve in CURVES:
        before = len(bad)
        p, b, table = load(curve, consts)
        c = build(p, table)
        if not (check_prime(c) and cert_n(c) == p):
            bad.append("%s: the primality certificate fails" % curve)
        for key, fs in table.items():
            n, F = int(key), 1
            for q, k in fs:
                F *= q ** k
            if (n - 1) % F or F * F <= n:
                bad.append("%s: the factor list of %s is not a part of n - 1 above sqrt n" % (curve, key))
        rc = root_cert(p, b)
        if not check_root(p, b, rc):
            bad.append("%s: the no-root certificate fails" % curve)
        print("gen-certs: %s: prime (certificate depth %d), no root: %s" %
              (curve, depth(c), "ok" if len(bad) == before else "FAILED"))
    want = render(consts)
    path = os.path.join(ROOT, OUT)
    have = open(path, encoding="utf-8").read() if os.path.exists(path) else None
    if have != want:
        bad.append("%s is stale; run tools/gen-certs.py --emit" % OUT)
    if bad:
        die("\n".join(bad))
    print("gen-certs: %s is current" % OUT)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--factor", nargs="*", metavar="CURVE")
    g.add_argument("--emit", action="store_true")
    g.add_argument("--check", action="store_true")
    ap.add_argument("--minutes", type=float, default=20.0)
    ap.add_argument("--force", action="store_true",
                    help="let --factor overwrite a hand-recorded JSON")
    a = ap.parse_args()
    consts = curve_constants()
    if a.factor is not None:
        curves = a.factor or CURVES
        for c in curves:
            if c not in CURVES:
                die("unknown curve %s (one of %s)" % (c, ", ".join(CURVES)))
        do_factor(curves, a.minutes, consts, a.force)
    elif a.emit:
        want = render(consts)
        path = os.path.join(ROOT, OUT)
        have = open(path, encoding="utf-8").read() if os.path.exists(path) else None
        if have != want:
            with open(path, "w", encoding="utf-8") as f:
                f.write(want)
            print("gen-certs: wrote %s" % OUT)
        else:
            print("gen-certs: %s is current" % OUT)
    else:
        do_check(consts)


if __name__ == "__main__":
    main()
