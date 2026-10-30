"""A small tokenizing scanner for Go source, shared by the normalizer.

Everything here works on BYTES, and every offset is a UTF-8 BYTE offset into
the file, which is what Go's own go/token reports. (A code-point index would
disagree with the oracle after the first non-ASCII byte in a comment.)

What it understands, and nothing more: the five lexical regions that can hide
a brace or the word `func` -- line comments, block comments, interpreted
strings, raw (backquoted) strings and rune literals -- plus enough token
structure to find top-level function declarations. It is not a parser.

    scan_regions(src)                  every comment and literal, in order
    strip_comments(src)                src with comments removed (Go's rule)
    refuse_literals(src, where)        raise on a raw string
    brace_depth_outside_literals(src)  net `{` minus `}`, regions ignored
    find_functions(src)                every top-level `func` declaration

Malformed input raises GoScanError naming the byte offset. Nothing is skipped
or guessed at.
"""

import re
from dataclasses import dataclass


class GoScanError(Exception):
    """Unterminated or refused input. The message names the byte offset."""


@dataclass(frozen=True)
class Region:
    """A comment or literal. `end` is exclusive."""

    kind: str  # line_comment | block_comment | string | raw_string | rune
    start: int
    end: int


@dataclass(frozen=True)
class FuncDecl:
    """A top-level function declaration that has a body.

    `func_offset` is the offset of the `func` keyword. `recv` is the receiver's
    base type name (`Point` for `(p *Point[P])`), or "-" for a plain function.
    The body is `src[body_start:body_end]`: every byte strictly between the
    outermost braces, so `body_start` is just past the `{` and `body_end` is the
    offset of the matching `}`. Bodyless declarations (assembly-backed or
    `//go:linkname` stubs) are not reported, so no field is ever None.
    """

    func_offset: int
    recv: str
    name: str
    body_start: int
    body_end: int


# One rune literal: a character or one escape between single quotes. The
# pattern is strict on purpose; a `'` that does not start one is an error, not
# something to skip. A character is any single UTF-8 sequence except quote,
# backslash and newline.
_RUNE = re.compile(
    rb"'(?:[^'\\\n\x80-\xff]|[\xc2-\xf4][\x80-\xbf]{1,3}"
    rb"|\\(?:[abfnrtv\\']|[0-7]{3}|x[0-9A-Fa-f]{2}"
    rb"|u[0-9A-Fa-f]{4}|U[0-9A-Fa-f]{8}))'"
)


def scan_regions(src: bytes) -> list:
    """Every comment and literal in `src`, in order."""
    out = []
    i = 0
    n = len(src)
    while i < n:
        c = src[i]
        if c == 0x2F and src.startswith(b"//", i):
            j = src.find(b"\n", i)
            j = n if j < 0 else j
            if j > i and src[j - 1] == 0x0D:  # leave a CR with its LF
                j -= 1
            out.append(Region("line_comment", i, j))
            i = j
        elif c == 0x2F and src.startswith(b"/*", i):
            j = src.find(b"*/", i + 2)
            if j < 0:
                raise GoScanError(
                    "unterminated block comment starting at byte offset %d" % i
                )
            out.append(Region("block_comment", i, j + 2))
            i = j + 2
        elif c == 0x22:  # "
            j = i + 1
            while True:
                if j >= n or src[j] == 0x0A:
                    raise GoScanError(
                        "unterminated string literal starting at byte offset %d" % i
                    )
                b = src[j]
                if b == 0x5C:  # backslash: skip the escaped byte
                    j += 2
                    continue
                if b == 0x22:
                    break
                j += 1
            out.append(Region("string", i, j + 1))
            i = j + 1
        elif c == 0x60:  # `
            j = src.find(b"`", i + 1)
            if j < 0:
                raise GoScanError(
                    "unterminated raw string literal starting at byte offset %d" % i
                )
            out.append(Region("raw_string", i, j + 1))
            i = j + 1
        elif c == 0x27:  # '
            m = _RUNE.match(src, i)
            if not m:
                raise GoScanError(
                    "invalid or unterminated rune literal starting at byte "
                    "offset %d (context %r)" % (i, bytes(src[i : i + 12]))
                )
            out.append(Region("rune", i, m.end()))
            i = m.end()
        else:
            i += 1
    return out


def strip_comments(src: bytes) -> bytes:
    """`src` without its comments.

    A line comment is removed up to, not including, its newline. A block
    comment containing a newline becomes b"\\n", otherwise b" ": the way Go's
    own scanner lets a comment act on semicolon insertion.
    """
    out = []
    pos = 0
    for r in scan_regions(src):
        if r.kind not in ("line_comment", "block_comment"):
            continue
        out.append(src[pos : r.start])
        if r.kind == "block_comment":
            out.append(b"\n" if b"\n" in src[r.start : r.end] else b" ")
        pos = r.end
    out.append(src[pos:])
    return b"".join(out)


def refuse_literals(src: bytes, where: str) -> None:
    """Raise GoScanError for the first raw (backquoted) string in `src`.

    Interpreted strings are allowed: the normalizer's line-based separator pass
    handles them (a `"` string cannot span lines), but it cannot handle a raw
    string, which can, and whose VALUE it would change by appending `;` inside.
    """
    for r in scan_regions(src):
        if r.kind == "raw_string":
            raise GoScanError(
                "%s: contains a %s at byte offset %d; the separator pass would "
                "change its value" % (where, r.kind, r.start)
            )


def brace_depth_outside_literals(src: bytes) -> int:
    """Net count of `{` minus `}`, ignoring comments and literals."""
    d = 0
    pos = 0
    for r in scan_regions(src) + [Region("end", len(src), len(src))]:
        gap = src[pos : r.start]
        d += gap.count(b"{") - gap.count(b"}")
        pos = r.end
    return d


# ---------------------------------------------------------------------------
# Top-level function declarations.

# Go inserts a semicolon at a newline after an identifier (that is not one of
# these keywords), a literal, `)`, `]`, `}`, or one of `++` `--`. Keywords other
# than the `break continue fallthrough return` four do not trigger it. The
# tokenizer emits `+ +` and `- -` as two single-character tokens, so `++` and
# `--` are recognised from the token list by `ends_stmt_at`, not by
# `_Tok.ends_stmt` alone.
_NO_SEMI_KEYWORDS = frozenset(
    "chan const default defer else for func go goto if import interface map "
    "package range select struct switch type var case".split()
)


@dataclass(frozen=True)
class _Tok:
    kind: str  # ident | lit | punct
    text: bytes
    start: int
    end: int
    nl_before: bool  # a newline (or line comment) separates it from the previous token

    @property
    def ends_stmt(self) -> bool:
        """Would a newline right after this token insert a semicolon?"""
        if self.kind == "lit":
            return True
        if self.kind == "ident":
            return self.text not in _NO_SEMI_KEYWORDS
        return self.text in (b")", b"]", b"}")


def ends_stmt_at(toks, k) -> bool:
    """Would a newline right after toks[k] insert a semicolon?

    `_Tok.ends_stmt`, plus `++` and `--`, which the tokenizer emits as two
    adjacent single-character tokens. A run of adjacent identical `+` (or `-`)
    tokens is read as Go's lexer reads it, greedily from the left: `+++` is
    `++` then `+`. Tokens with any byte between them (`+ +`) are not a `++`.
    """
    t = toks[k]
    if t.text not in (b"+", b"-") or t.kind != "punct":
        return t.ends_stmt
    j = k
    while j > 0 and toks[j - 1].kind == "punct" and toks[j - 1].text == t.text \
            and toks[j - 1].end == toks[j].start:
        j -= 1
    return (k - j) % 2 == 1


def _is_ident_byte(b: int) -> bool:
    return b == 0x5F or 0x30 <= b <= 0x39 or 0x41 <= b <= 0x5A or 0x61 <= b <= 0x7A or b >= 0x80


def tokens(src: bytes) -> list:
    regions = scan_regions(src)
    toks = []
    ri = 0
    i = 0
    n = len(src)
    nl = False
    while i < n:
        if ri < len(regions) and regions[ri].start == i:
            r = regions[ri]
            ri += 1
            if r.kind == "line_comment":
                nl = True
            elif r.kind == "block_comment":
                nl = nl or b"\n" in src[r.start : r.end]
            else:
                toks.append(_Tok("lit", src[r.start : r.end], r.start, r.end, nl))
                nl = False
            i = r.end
            continue
        b = src[i]
        if b == 0x0A:
            nl = True
            i += 1
        elif b in (0x20, 0x09, 0x0D):
            i += 1
        elif _is_ident_byte(b):
            j = i + 1
            while j < n and _is_ident_byte(src[j]):
                j += 1
            kind = "lit" if 0x30 <= b <= 0x39 else "ident"
            toks.append(_Tok(kind, src[i:j], i, j, nl))
            nl = False
            i = j
        else:
            toks.append(_Tok("punct", src[i : i + 1], i, i + 1, nl))
            nl = False
            i += 1
    return toks


_OPEN = {b"(": b")", b"[": b"]", b"{": b"}"}
_CLOSE = frozenset(_OPEN.values())


def _match(toks, k, what):
    """Index of the token closing the bracket opened at toks[k]."""
    d = 0
    for j in range(k, len(toks)):
        t = toks[j]
        if t.kind != "punct":
            continue
        if t.text in _OPEN:
            d += 1
        elif t.text in _CLOSE:
            d -= 1
            if d == 0:
                return j
    raise GoScanError(
        "unterminated %s: %r opened at byte offset %d is never closed"
        % (what, toks[k].text.decode(), toks[k].start)
    )


def _starts_decl(toks, k):
    """Is the `func` at toks[k] the start of a declaration (not a func type)?"""
    if k == 0:
        return True
    prev = toks[k - 1]
    return prev.text == b";" or (toks[k].nl_before and prev.ends_stmt)


def _is(t, text):
    return t.kind == "punct" and t.text == text


def _parse_func(toks, k):
    """Parse the declaration whose `func` is toks[k].

    Returns (FuncDecl or None, index of the first token after the declaration).
    """
    func_tok = toks[k]
    j = k + 1
    recv = b"-"
    if j < len(toks) and _is(toks[j], b"("):
        close = _match(toks, j, "receiver")
        base = None
        for t in toks[j + 1 : close]:
            if _is(t, b"["):
                break
            if t.kind == "ident":
                base = t.text
        if base is None:
            raise GoScanError("no receiver type at byte offset %d" % toks[j].start)
        recv = base
        j = close + 1
    if j >= len(toks) or toks[j].kind != "ident":
        raise GoScanError("func at byte offset %d has no name" % func_tok.start)
    name = toks[j].text
    j += 1
    if j < len(toks) and _is(toks[j], b"["):  # type parameters
        j = _match(toks, j, "type parameter list") + 1
    if j >= len(toks) or not _is(toks[j], b"("):
        raise GoScanError(
            "func %s at byte offset %d has no parameter list"
            % (name.decode(), func_tok.start)
        )
    j = _match(toks, j, "parameter list") + 1
    # The result type, then the body's `{` -- or the end of a bodyless
    # declaration. A `{` right after `struct` or `interface` belongs to a type
    # literal, not to the body.
    while j < len(toks):
        t = toks[j]
        if t.nl_before and toks[j - 1].ends_stmt:
            if _is(t, b"{"):
                raise GoScanError(
                    "func %s at byte offset %d: its body's '{' at byte offset %d "
                    "is on the line after the signature (not valid Go)"
                    % (name.decode(), func_tok.start, t.start)
                )
            return None, j  # newline ended the declaration: no body
        if _is(t, b";"):
            return None, j + 1
        if t.kind == "punct" and t.text in (b"(", b"["):
            j = _match(toks, j, "result type") + 1
            continue
        if _is(t, b"{"):
            if toks[j - 1].kind == "ident" and toks[j - 1].text in (b"struct", b"interface"):
                j = _match(toks, j, "type literal") + 1
                continue
            close = _match(
                toks, j,
                "function body of %s (func at byte offset %d)"
                % (name.decode(), func_tok.start),
            )
            decl = FuncDecl(
                func_tok.start,
                recv.decode("utf-8"),
                name.decode("utf-8"),
                t.end,
                toks[close].start,
            )
            after = close + 1
            if after < len(toks) and not (
                toks[after].nl_before or _is(toks[after], b";")
            ):
                raise GoScanError(
                    "func %s at byte offset %d: no newline or ';' after its body, "
                    "found %r at byte offset %d"
                    % (name.decode(), func_tok.start, toks[after].text.decode("utf-8", "replace"),
                       toks[after].start)
                )
            return decl, after
        j += 1
    return None, j  # end of file: bodyless


def find_functions(src: bytes) -> list:
    """Every top-level function declaration that has a body, in source order.

    A declaration is a `func` token at bracket depth zero, outside comments and
    literals, that begins a declaration (so not `var f func()` or `type F
    func()`, and not a func literal inside a body or a `var (...)` block).
    """
    toks = tokens(src)
    out = []
    depth = 0
    k = 0
    while k < len(toks):
        t = toks[k]
        if depth == 0 and t.kind == "ident" and t.text == b"func" and _starts_decl(toks, k):
            decl, k = _parse_func(toks, k)
            if decl is not None:
                out.append(decl)
            continue
        if t.kind == "punct":
            if t.text in _OPEN:
                depth += 1
            elif t.text in _CLOSE:
                depth -= 1
                if depth < 0:
                    raise GoScanError(
                        "unmatched %r at byte offset %d"
                        % (t.text.decode(), t.start)
                    )
        k += 1
    return out
