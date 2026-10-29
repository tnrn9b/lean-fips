"""Load and verify tools/manifest.toml: the pinned Go files and what the
normalizer derives from them.

This module only loads and checks; tools/normalize-go.py does the deriving.
Every problem is a `ManifestError` that names the entry and the key at fault.
"""

import hashlib
import os
import sys
from dataclasses import dataclass


def require_python(version_info):
    """Refuse a Python without tomllib (added in 3.11), saying why."""
    if tuple(version_info[:2]) < (3, 11):
        raise SystemExit(
            "manifest.py needs Python 3.11 or newer (for tomllib); this is "
            "Python %s. Run it with python3.11 or later."
            % ".".join(str(v) for v in version_info[:3])
        )


require_python(sys.version_info)

import tomllib  # noqa: E402  (after the version check, so the error is ours)


class ManifestError(Exception):
    pass


@dataclass(frozen=True)
class Rewrite:
    tag: str
    needle: str
    replacement: str
    why: str


@dataclass(frozen=True)
class Function:
    name: str
    prefix: str
    params: list[str]
    rewrites: list[Rewrite]


@dataclass(frozen=True)
class PinnedFile:
    path: str
    sha256: str
    package: str
    out: str | None
    lean_module: str | None
    lean_namespace: str | None
    functions: list[Function]


def _get(table, key, typ, where, required=True, default=None):
    if key not in table:
        if required:
            raise ManifestError("%s: missing key %r" % (where, key))
        return default
    val = table[key]
    if not isinstance(val, typ):
        raise ManifestError(
            "%s: key %r must be %s, got %s"
            % (where, key, typ.__name__, type(val).__name__)
        )
    return val


def _no_unknown_keys(table, allowed, where, table_name):
    for key in table:
        if key not in allowed:
            raise ManifestError(
                "%s: unknown key %r in table %s (allowed: %s)"
                % (where, key, table_name, ", ".join(sorted(allowed)))
            )


def _tables(table, key, where, required=True):
    """The list of tables under `key`; every element must itself be a table."""
    val = _get(table, key, list, where, required=required, default=[])
    for k, el in enumerate(val):
        if not isinstance(el, dict):
            raise ManifestError(
                "%s %s[%d]: must be a table, got %s"
                % (where, key, k, type(el).__name__)
            )
    return val


def _string_list(table, key, where):
    val = _get(table, key, list, where)
    if not all(isinstance(v, str) for v in val):
        raise ManifestError("%s: key %r must be a list of str" % (where, key))
    return val


def _rewrite(table, where):
    _no_unknown_keys(table, {"tag", "needle", "replacement", "why"}, where,
                     "[[file.function.rewrite]]")
    return Rewrite(
        tag=_get(table, "tag", str, where),
        needle=_get(table, "needle", str, where),
        replacement=_get(table, "replacement", str, where),
        why=_get(table, "why", str, where),
    )


def _function(table, where):
    name = _get(table, "name", str, where)
    where = "%s (%s)" % (where, name)
    _no_unknown_keys(table, {"name", "prefix", "params", "rewrite"}, where,
                     "[[file.function]]")
    rewrites = [
        _rewrite(r, "%s rewrite[%d]" % (where, k))
        for k, r in enumerate(_tables(table, "rewrite", where, required=False))
    ]
    return Function(
        name=name,
        prefix=_get(table, "prefix", str, where),
        params=_string_list(table, "params", where),
        rewrites=rewrites,
    )


def _file(table, index):
    where = "file[%d]" % index
    path = _get(table, "path", str, where)
    where = "%s (%s)" % (where, path)
    _no_unknown_keys(
        table,
        {"path", "sha256", "package", "out", "lean_module", "lean_namespace", "function"},
        where, "[[file]]",
    )
    functions = [
        _function(fn, "%s function[%d]" % (where, k))
        for k, fn in enumerate(_tables(table, "function", where, required=False))
    ]
    out = _get(table, "out", str, where, required=False)
    if functions and out is None:
        raise ManifestError("%s: has functions but no 'out' to emit them to" % where)
    if out is not None:
        for key in ("lean_module", "lean_namespace"):
            if key not in table:
                raise ManifestError(
                    "%s: has 'out' (%s) but no %r; a derived file needs both "
                    "lean_module and lean_namespace" % (where, out, key)
                )
    seen = set()
    for fn in functions:
        if fn.name in seen:
            raise ManifestError("%s: duplicate function %r" % (where, fn.name))
        seen.add(fn.name)
    return PinnedFile(
        path=path,
        sha256=_get(table, "sha256", str, where),
        package=_get(table, "package", str, where),
        out=out,
        lean_module=_get(table, "lean_module", str, where, required=False),
        lean_namespace=_get(table, "lean_namespace", str, where, required=False),
        functions=functions,
    )


def load_manifest(path: str) -> list[PinnedFile]:
    try:
        with open(path, "rb") as f:
            data = tomllib.load(f)
    except (OSError, tomllib.TOMLDecodeError) as e:
        raise ManifestError("%s: cannot load manifest: %s" % (path, e))
    _no_unknown_keys(data, {"file"}, path, "top level")
    tables = _tables(data, "file", path)
    files = [_file(t, k) for k, t in enumerate(tables)]
    owner = {}
    for pf in files:
        for fn in pf.functions:
            if fn.prefix in owner:
                raise ManifestError(
                    "duplicate Lean prefix %r: %s (%s) and %s (%s) would define "
                    "the same names" % (fn.prefix, owner[fn.prefix][0],
                                        owner[fn.prefix][1], pf.path, fn.name)
                )
            owner[fn.prefix] = (pf.path, fn.name)
    return files


def verify_pins(files: list[PinnedFile], root: str) -> None:
    for pf in files:
        full = os.path.join(root, pf.path)
        try:
            with open(full, "rb") as f:
                got = hashlib.sha256(f.read()).hexdigest()
        except OSError as e:
            raise ManifestError("%s: cannot read pinned file: %s" % (pf.path, e))
        if got != pf.sha256:
            raise ManifestError(
                "sha256 mismatch on %s\n  expected %s\n  got      %s\n"
                "The pinned go1.24.7 source is the version of record; refusing to "
                "re-baseline." % (pf.path, pf.sha256, got)
            )
