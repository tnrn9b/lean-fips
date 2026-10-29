"""Load and verify tools/manifest.toml: the pinned Go files and what the
normalizer derives from them.

This module only loads and checks; tools/normalize-go.py does the deriving.
Every problem is a `ManifestError` that names the entry and the key at fault.
"""

import hashlib
import os
import tomllib
from dataclasses import dataclass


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


def _string_list(table, key, where):
    val = _get(table, key, list, where)
    if not all(isinstance(v, str) for v in val):
        raise ManifestError("%s: key %r must be a list of str" % (where, key))
    return val


def _rewrite(table, where):
    return Rewrite(
        tag=_get(table, "tag", str, where),
        needle=_get(table, "needle", str, where),
        replacement=_get(table, "replacement", str, where),
        why=_get(table, "why", str, where),
    )


def _function(table, where):
    name = _get(table, "name", str, where)
    where = "%s (%s)" % (where, name)
    rewrites = [
        _rewrite(r, "%s rewrite[%d]" % (where, k))
        for k, r in enumerate(_get(table, "rewrite", list, where, required=False, default=[]))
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
    functions = [
        _function(fn, "%s function[%d]" % (where, k))
        for k, fn in enumerate(_get(table, "function", list, where, required=False, default=[]))
    ]
    out = _get(table, "out", str, where, required=False)
    if functions and out is None:
        raise ManifestError("%s: has functions but no 'out' to emit them to" % where)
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
    tables = _get(data, "file", list, path)
    return [_file(t, k) for k, t in enumerate(tables)]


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
