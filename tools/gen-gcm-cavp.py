#!/usr/bin/env python3
"""Write tools/kat/gcm-cavp.tsv: the selection of NIST CAVP's GCM vectors that
the known-answer tables (tools/gen-gcm-kat.sh) are built from.

    tools/gen-gcm-cavp.py ZIP           write tools/kat/gcm-cavp.tsv from ZIP
    tools/gen-gcm-cavp.py --check ZIP   derive the selection from ZIP and fail
                                        if the committed file differs
    tools/gen-gcm-cavp.py --check       check only the committed file: its own
                                        header (the recorded sha256s and the
                                        row counts), and that the three
                                        tables Tests/GCMCavp*.lean name its
                                        sha256 and hold its rows, in order
                                        (needs neither the archive nor Go)

ZIP is gcmtestvectors.zip ("CAVS 14.0"), fetched from
  https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/mac/gcmtestvectors.zip
Its sha256 and the sha256 of each of the six members read here are fixed below;
any other archive, any other member list and any member whose bytes differ is
REFUSED, never re-baselined. The archive itself is not committed.

Selection. For each group [Keylen][IVlen][PTlen][AADlen][Taglen] whose Taglen
is one of 96, 104, 112, 120, 128 (Keylen 256) or 96, 128 (Keylen 128 and 192):
  * from the encrypt file (gcmEncryptExtIV<Keylen>.rsp) the entry Count = 0;
  * from the decrypt file (gcmDecrypt<Keylen>.rsp) the entry with the lowest
    Count whose result is FAIL (a group with none is counted and reported).
Tag lengths of 32 and 64 bits are refused by Go's `New` and are not selected.

Row (tab separated; the header lines start with `#`):
  kind  bits  file  group  count  key  iv  input  aad  ct  tag
`kind` is `enc` or `fail`. `group` is `IVlen/PTlen/AADlen/Taglen`, all in bits.
All data columns are lowercase hex (possibly empty). For an `enc` row `input`
is the plaintext (PT) and `ct` the ciphertext (CT) the encrypt file gives; for
a `fail` row `input` is the ciphertext (CT) the decrypt file gives, which must
not authenticate under `tag`, and `ct` is empty.
"""
import hashlib
import io
import os
import re
import sys
import zipfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TSV = os.path.join(ROOT, "tools", "kat", "gcm-cavp.tsv")

URL = ("https://csrc.nist.gov/CSRC/media/Projects/"
       "Cryptographic-Algorithm-Validation-Program/documents/mac/gcmtestvectors.zip")
ZIP_SHA = "f9fc479e134cde2980b3bb7cddbcb567b2cd96fd753835243ed067699f26a023"
MEMBERS = {
    "gcmEncryptExtIV128.rsp": "30156236f768b0d81e58a3e5bd3bd79ce294cf9ef0ba0a84cf7b869c89ebd9fd",
    "gcmEncryptExtIV192.rsp": "86827942bf67d1c67f34532bd057adf0a41cd911396a36023d9033f89fc6f571",
    "gcmEncryptExtIV256.rsp": "4448b4998c3f58cd9f5542ddf7c573189a721ff3d3ac24cd5177bb4910a787f8",
    "gcmDecrypt128.rsp": "0d1f98d0c9e176ede1f3e85484dd13de92c3436ca97df378ec3481e04c19a732",
    "gcmDecrypt192.rsp": "ca65640844441d58828e29bff87b7ec4571ef6778f4c331fc06697264edb2ffd",
    "gcmDecrypt256.rsp": "ed318735a517d5a85c82d2846c23dcf56e57a352fb0f0a163d9e7617a7bd12ad",
}
TAGS = {128: (96, 128), 192: (96, 128), 256: (96, 128)}
EXPECT_ENC = {128: 150, 192: 150, 256: 150}


def die(msg):
    print("gen-gcm-cavp: " + msg, file=sys.stderr)
    sys.exit(1)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def load_members(path):
    with open(path, "rb") as f:
        raw = f.read()
    if sha(raw) != ZIP_SHA:
        die("%s has sha256 %s, not the pinned archive's %s; REFUSING" % (path, sha(raw), ZIP_SHA))
    z = zipfile.ZipFile(io.BytesIO(raw))
    names = sorted(i.filename for i in z.infolist())
    if names != sorted(MEMBERS):
        die("the archive's members are %s, not the expected six; REFUSING" % names)
    out = {}
    for name, want in MEMBERS.items():
        data = z.read(name)
        if sha(data) != want:
            die("member %s has sha256 %s, expected %s; REFUSING" % (name, sha(data), want))
        out[name] = data.decode("ascii")
    return out


def entries(text):
    """Yield (group, count, fields) for every entry of an .rsp file. `group` is
    the dict of the preceding [Name = value] lines; `fields` maps the entry's
    names to their values (FAIL is the key `FAIL` with value True)."""
    group = {}
    cur = None
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            if cur is not None and not line:
                yield cur
                cur = None
            continue
        m = re.fullmatch(r"\[(\w+) = (\d+)\]", line)
        if m:
            if cur is not None:
                yield cur
                cur = None
            if m.group(1) == "Keylen":
                group = {}
            group[m.group(1)] = int(m.group(2))
            continue
        if line == "FAIL":
            cur[2]["FAIL"] = True
            continue
        m = re.fullmatch(r"(\w+) =\s*([0-9a-fA-F]*)", line)
        if not m:
            die("unreadable line %r" % line)
        if m.group(1) == "Count":
            if cur is not None:
                yield cur
            cur = (dict(group), int(m.group(2)), {})
        else:
            cur[2][m.group(1)] = m.group(2).lower()
    if cur is not None:
        yield cur


def select(members):
    rows = []
    nofail = 0
    for bits in (128, 192, 256):
        tags = TAGS[bits]
        enc_name = "gcmEncryptExtIV%d.rsp" % bits
        dec_name = "gcmDecrypt%d.rsp" % bits
        seen = {}
        for g, count, f in entries(members[enc_name]):
            if g["Keylen"] != bits or g["Taglen"] not in tags:
                continue
            key = (g["IVlen"], g["PTlen"], g["AADlen"], g["Taglen"])
            if count == 0:
                if key in seen:
                    die("%s: group %s twice" % (enc_name, key))
                seen[key] = True
                for n in ("Key", "IV", "PT", "AAD", "CT", "Tag"):
                    if n not in f:
                        die("%s: Count 0 of %s lacks %s" % (enc_name, key, n))
                rows.append(("enc", bits, enc_name, key, count, f["Key"], f["IV"], f["PT"],
                             f["AAD"], f["CT"], f["Tag"]))
        encs = {r[3] for r in rows if r[0] == "enc" and r[1] == bits}
        fails = {}
        groups = set()
        for g, count, f in entries(members[dec_name]):
            if g["Keylen"] != bits or g["Taglen"] not in tags:
                continue
            key = (g["IVlen"], g["PTlen"], g["AADlen"], g["Taglen"])
            groups.add(key)
            if f.get("FAIL") and key not in fails:
                for n in ("Key", "IV", "CT", "AAD", "Tag"):
                    if n not in f:
                        die("%s: Count %d of %s lacks %s" % (dec_name, count, key, n))
                fails[key] = (count, f)
        if groups != encs:
            die("%s and %s have different groups" % (enc_name, dec_name))
        nofail += len(groups - set(fails))
        for key in sorted(fails):
            count, f = fails[key]
            rows.append(("fail", bits, dec_name, key, count, f["Key"], f["IV"], f["CT"],
                         f["AAD"], "", f["Tag"]))
    return rows, nofail


def counts(rows):
    c = {}
    for r in rows:
        c[(r[0], r[1])] = c.get((r[0], r[1]), 0) + 1
    return c


def render(rows, nofail):
    c = counts(rows)
    out = [
        "# NIST CAVP GCM selection, written by tools/gen-gcm-cavp.py; do not edit by hand.",
        "# archive  gcmtestvectors.zip (CAVS 14.0)",
        "# url      " + URL,
        "# sha256   archive " + ZIP_SHA,
    ]
    for name in MEMBERS:
        out.append("# sha256   %s %s" % (name, MEMBERS[name]))
    for bits in (128, 192, 256):
        out.append("# rows     enc %d %d" % (bits, c.get(("enc", bits), 0)))
    for bits in (128, 192, 256):
        out.append("# rows     fail %d %d" % (bits, c.get(("fail", bits), 0)))
    out.append("# nofail   %d" % nofail)
    out.append("# columns  kind bits file group(IVlen/PTlen/AADlen/Taglen) count key iv input aad ct tag")
    for r in rows:
        kind, bits, fn, key, count, k, iv, inp, aad, ct, tag = r
        out.append("\t".join([kind, str(bits), fn, "/".join(map(str, key)), str(count),
                              k, iv, inp, aad, ct, tag]))
    return "\n".join(out) + "\n"


def check_header():
    if not os.path.isfile(TSV):
        die("%s is missing" % TSV)
    with open(TSV, "r", encoding="ascii") as f:
        lines = f.read().split("\n")
    shas = {}
    rowc = {}
    nofail = None
    actual = {}
    for ln in lines:
        if not ln:
            continue
        if ln.startswith("#"):
            p = ln[1:].split()
            if len(p) >= 3 and p[0] == "sha256":
                shas[p[1]] = p[2]
            elif len(p) == 4 and p[0] == "rows":
                rowc[(p[1], int(p[2]))] = int(p[3])
            elif len(p) == 2 and p[0] == "nofail":
                nofail = int(p[1])
            continue
        col = ln.split("\t")
        if len(col) != 11:
            die("row with %d columns: %s" % (len(col), ln[:60]))
        actual[(col[0], int(col[1]))] = actual.get((col[0], int(col[1])), 0) + 1
    want = {"archive": ZIP_SHA, **MEMBERS}
    if shas != want:
        die("the recorded sha256s differ from the pinned ones")
    if rowc != actual:
        die("the recorded row counts %s differ from the rows %s" % (rowc, actual))
    for bits, n in EXPECT_ENC.items():
        if actual.get(("enc", bits)) != n:
            die("enc rows for %d: %s, expected %d" % (bits, actual.get(("enc", bits)), n))
    tot = sum(v for (k, _), v in actual.items() if k == "enc")
    if nofail is None or nofail != tot - sum(v for (k, _), v in actual.items() if k == "fail"):
        die("the recorded nofail count is inconsistent with the rows")
    print("gen-gcm-cavp: %s header OK: %s; %d groups without FAIL" % (
        os.path.relpath(TSV, ROOT), ", ".join("%s%d=%d" % (k, b, v) for (k, b), v in sorted(actual.items())),
        nofail))


def check_tables():
    """Offline: the three tables Tests/GCMCavp{128,192,256}.lean hold exactly
    the rows of the committed selection, in its order, and name its sha256 in
    their headers. Needs neither the archive nor Go (tools/gen-gcm-kat.sh
    --check re-derives the tables with Go; this is what is left without it)."""
    with open(TSV, "rb") as f:
        tsv_sha = hashlib.sha256(f.read()).hexdigest()
    want = {128: [], 192: [], 256: []}
    with open(TSV, "r", encoding="ascii") as f:
        for ln in f.read().split("\n"):
            if not ln or ln.startswith("#"):
                continue
            c = ln.split("\t")
            kind, bits = c[0], int(c[1])
            label = '"%s %s #%s"' % (c[2], c[3], c[4])
            if kind == "enc":
                row = ('{ label := %s, kind := .enc, bits := %d, key := "%s", iv := "%s", '
                       'pt := "%s", aad := "%s", ct := "%s", tag := "%s" }'
                       % (label, bits, c[5], c[6], c[7], c[8], c[9], c[10]))
            elif kind == "fail":
                row = ('{ label := %s, kind := .fail, bits := %d, key := "%s", iv := "%s", '
                       'pt := "", aad := "%s", ct := "%s", tag := "%s" }'
                       % (label, bits, c[5], c[6], c[8], c[7], c[10]))
            else:
                die("row of kind %s" % kind)
            want[bits].append(row)
    for bits in (128, 192, 256):
        path = os.path.join(ROOT, "Tests", "GCMCavp%d.lean" % bits)
        with open(path, "r", encoding="utf-8") as f:
            text = f.read()
        if "tools/kat/gcm-cavp.tsv  sha256 " + tsv_sha not in text:
            die("%s does not name the sha256 of %s (%s)" % (os.path.relpath(path, ROOT),
                                                              os.path.relpath(TSV, ROOT), tsv_sha))
        have = [ln[2:] for ln in text.split("\n") if ln.startswith(("  { label := ", ", { label := "))]
        if have != want[bits]:
            bad = next((i for i, (a, b) in enumerate(zip(have, want[bits])) if a != b),
                       min(len(have), len(want[bits])))
            die("%s: its rows differ from the selection (%d against %d rows; first difference at row %d)"
                % (os.path.relpath(path, ROOT), len(have), len(want[bits]), bad))
    print("gen-gcm-cavp: the three tables hold the %d rows of the selection (sha256 %s)"
          % (sum(len(v) for v in want.values()), tsv_sha[:8]))


def main(argv):
    args = argv[1:]
    check = False
    if args and args[0] == "--check":
        check = True
        args = args[1:]
    if len(args) > 1 or (not check and len(args) != 1):
        print(__doc__.split("\n\n")[0], file=sys.stderr)
        sys.exit(2)
    if check and not args:
        check_header()
        check_tables()
        return
    rows, nofail = select(load_members(args[0]))
    c = counts(rows)
    for bits, n in EXPECT_ENC.items():
        if c.get(("enc", bits), 0) != n:
            die("enc rows for %d: %d, expected %d" % (bits, c.get(("enc", bits), 0), n))
    text = render(rows, nofail)
    print("gen-gcm-cavp: %s; %d groups with no FAIL" % (
        ", ".join("%s%d=%d" % (k, b, v) for (k, b), v in sorted(c.items())), nofail))
    if check:
        if not os.path.isfile(TSV) or open(TSV, "r", encoding="ascii").read() != text:
            die("%s is STALE or missing" % TSV)
        check_header()
    else:
        with open(TSV, "w", encoding="ascii", newline="\n") as f:
            f.write(text)
        print("gen-gcm-cavp: wrote %s" % os.path.relpath(TSV, ROOT))


if __name__ == "__main__":
    main(sys.argv)
