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
class Rename:
    """A function's `rename` (`[[file.function.rename]]`): the name `to` it
    is written under, at its declaration and at each of its `calls` calls in
    the bodies of the package's manifest functions, and `why`.
    `calls_unlisted` counts its calls in the bodies of the package's
    functions the manifest does not list, which are left as they are
    (default 0). See RENAME_TAG in tools/normalize-go.py."""
    to: str
    calls: int
    why: str
    calls_unlisted: int = 0


@dataclass(frozen=True)
class Function:
    name: str
    prefix: str
    params: list[str] | None
    rewrites: list[Rewrite]
    receiver: str = "-"
    rename: Rename | None = None

    @property
    def key(self) -> str:
        """`Name` for a plain function, `Recv.Name` for a method: how the
        function is named in messages, in `translate` and in the AST table."""
        return self.name if self.receiver == "-" else "%s.%s" % (self.receiver, self.name)


@dataclass(frozen=True)
class PinnedFile:
    path: str
    sha256: str
    package: str
    out: str | None
    lean_module: str | None
    lean_namespace: str | None
    functions: list[Function]
    translate: list[str] | None = None
    std: bool = False
    # The functions translated whole, with their signatures and the package's
    # declarations, by `Go.lowerProgFn` (`is_whole` in tools/normalize-go.py).
    whole: list[str] | None = None
    # The functions translated whole by `Go.lowerProgFn` in the module's
    # link section, for a program linked from several packages (`is_link` in
    # tools/normalize-go.py), and how that section names its package
    # (`link_name`, for `Go.Pkg.withName`; absent when the package's
    # functions keep their unqualified names) and the packages it calls into
    # (`link_imports`, by the `link_name` of their files).
    link: list[str] | None = None
    link_name: str | None = None
    link_imports: list[str] | None = None
    # The packages without a `link_name` whose functions the link functions
    # call by their unqualified names, as one linked set (`link_with`, by
    # `package`; `emit_link_with_fns` in tools/normalize-go.py).
    link_with: list[str] | None = None
    # With `link_with`: the linked set the file's link functions belong to,
    # when one package makes several (the four nistec curves, each its own
    # program). Files of one package with the same `link_set` are one set; a
    # package whose files give none is one set.
    link_set: str | None = None
    # In the Phase 0 form (no `translate` list), the link functions whose
    # `<prefix>Ast` is not emitted: they are translated only whole.
    link_only: list[str] | None = None
    # The functions of the `link_imports` packages that the link functions
    # call and that lowering is told are read-only (`Go.Pkg.withReadOnly`),
    # each by the name a body calls it with, `byteorder.BEUint64`.
    read_only: list[str] | None = None

    def translates(self, fn: Function) -> bool:
        """Is `fn` one whose `<prefix>Ast` is emitted? With no `translate`
        list, every function of the file is (the Phase 0 form), except the
        `link_only` ones."""
        if self.translate is None:
            return fn.key not in (self.link_only or [])
        return fn.key in self.translate

    @property
    def set_path(self) -> str:
        """The file's path below crypto/internal/, as tools/phase1-set.tsv
        writes it: `package` is the package path below fips140, and
        `fips140` names the root package itself. For a standard-library file
        outside fips140 (`std`), `package` is its import path and this is the
        path below GOROOT/src, e.g. `math/bits/bits.go`."""
        base = os.path.basename(self.path)
        if self.std:
            return "%s/%s" % (self.package, base)
        if self.package == "fips140":
            return "fips140/%s" % base
        return "fips140/%s/%s" % (self.package, base)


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


def _string_list(table, key, where, required=True):
    val = _get(table, key, list, where, required=required)
    if val is None:
        return None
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


def _rename(table, where):
    _no_unknown_keys(table, {"to", "calls", "calls_unlisted", "why"}, where,
                     "[[file.function.rename]]")
    calls = _get(table, "calls", int, where)
    if isinstance(calls, bool) or calls < 0:
        raise ManifestError("%s: key 'calls' must be a count" % where)
    unlisted = _get(table, "calls_unlisted", int, where, required=False, default=0)
    if isinstance(unlisted, bool) or unlisted < 0:
        raise ManifestError("%s: key 'calls_unlisted' must be a count" % where)
    return Rename(to=_get(table, "to", str, where), calls=calls, why=_get(table, "why", str, where),
                  calls_unlisted=unlisted)


def _function(table, where):
    name = _get(table, "name", str, where)
    where = "%s (%s)" % (where, name)
    _no_unknown_keys(table, {"name", "receiver", "prefix", "params", "rewrite", "rename"}, where,
                     "[[file.function]]")
    rewrites = [
        _rewrite(r, "%s rewrite[%d]" % (where, k))
        for k, r in enumerate(_tables(table, "rewrite", where, required=False))
    ]
    renames = [
        _rename(r, "%s rename[%d]" % (where, k))
        for k, r in enumerate(_tables(table, "rename", where, required=False))
    ]
    receiver = _get(table, "receiver", str, where, required=False, default="-")
    if len(renames) > 1:
        raise ManifestError("%s: more than one rename" % where)
    if renames and receiver != "-":
        raise ManifestError("%s: a method is not renamed (its key is its receiver's)" % where)
    if renames and renames[0].to == name:
        raise ManifestError("%s: a rename to the same name" % where)
    return Function(
        name=name,
        prefix=_get(table, "prefix", str, where),
        params=_string_list(table, "params", where, required=False),
        rewrites=rewrites,
        receiver=receiver,
        rename=renames[0] if renames else None,
    )


def _file(table, index):
    where = "file[%d]" % index
    path = _get(table, "path", str, where)
    where = "%s (%s)" % (where, path)
    _no_unknown_keys(
        table,
        {"path", "sha256", "package", "out", "lean_module", "lean_namespace", "function",
         "translate", "std", "whole", "link", "link_name", "link_imports", "link_only",
         "link_with", "link_set", "read_only"},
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
        if fn.key in seen:
            raise ManifestError("%s: duplicate function %r" % (where, fn.key))
        seen.add(fn.key)
    translate = _string_list(table, "translate", where, required=False)
    for t in translate or []:
        if t not in seen:
            raise ManifestError(
                "%s: translate names %r, which is not a function of this file" % (where, t))
    whole = _string_list(table, "whole", where, required=False)
    for t in whole or []:
        if t not in seen:
            raise ManifestError(
                "%s: whole names %r, which is not a function of this file" % (where, t))
        if translate is not None and t in translate:
            raise ManifestError(
                "%s: %r is listed under both translate and whole" % (where, t))
    link = _string_list(table, "link", where, required=False)
    for t in link or []:
        if t not in seen:
            raise ManifestError(
                "%s: link names %r, which is not a function of this file" % (where, t))
        if t in (whole or []):
            raise ManifestError("%s: %r is listed under both whole and link" % (where, t))
        if translate is not None and t in translate:
            raise ManifestError(
                "%s: %r is listed under both translate and link" % (where, t))
    link_only = _string_list(table, "link_only", where, required=False)
    if link_only is not None and translate is not None:
        raise ManifestError("%s: link_only is for a file with no translate list" % where)
    for t in link_only or []:
        if t not in (link or []):
            raise ManifestError("%s: link_only names %r, which is not under link" % (where, t))
    link_with = _string_list(table, "link_with", where, required=False)
    if link_with is not None:
        if not link:
            raise ManifestError("%s: link_with is for a file with link functions" % where)
        if "link_name" in table:
            raise ManifestError("%s: link_with may not be combined with link_name" % where)
    link_imports = _string_list(table, "link_imports", where, required=False)
    read_only = _string_list(table, "read_only", where, required=False)
    for t in read_only or []:
        pkg, _, name = t.partition(".")
        if name and pkg in (link_imports or []) and name.isidentifier():
            continue
        if not name and t.isidentifier() and link:
            continue  # a function of the package itself (checked by the normalizer)
        raise ManifestError("%s: read_only names %r, which is neither `p.F` for a package p "
                            "under link_imports nor the name of a function of the package"
                            % (where, t))
    link_set = _get(table, "link_set", str, where, required=False)
    if link_set is not None:
        if link_with is None:
            raise ManifestError("%s: link_set is for a file with link_with" % where)
        if not link_set.isidentifier() or not link_set.isascii():
            raise ManifestError("%s: link_set must be an identifier, got %r" % (where, link_set))
    return PinnedFile(
        path=path,
        sha256=_get(table, "sha256", str, where),
        package=_get(table, "package", str, where),
        out=out,
        lean_module=_get(table, "lean_module", str, where, required=False),
        lean_namespace=_get(table, "lean_namespace", str, where, required=False),
        functions=functions,
        translate=translate,
        std=_get(table, "std", bool, where, required=False, default=False),
        whole=whole,
        link=link,
        link_name=_get(table, "link_name", str, where, required=False),
        link_imports=link_imports,
        link_only=link_only,
        link_with=link_with,
        link_set=link_set,
        read_only=read_only,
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
    # Files that share an `out` are one generated module: one Go package, one
    # Lean module and one namespace.
    by_out = {}
    for pf in files:
        if pf.out is None:
            continue
        first = by_out.setdefault(pf.out, pf)
        for key in ("package", "lean_module", "lean_namespace"):
            if getattr(pf, key) != getattr(first, key):
                raise ManifestError(
                    "%s and %s share out %r but differ in %r (%r, %r)"
                    % (first.path, pf.path, pf.out, key,
                       getattr(first, key), getattr(pf, key)))
    # A prefix names definitions in its file's namespace, so it must be unique
    # within that namespace (and may recur in another).
    owner = {}
    for pf in files:
        for fn in pf.functions:
            k = (pf.lean_namespace, fn.prefix)
            if k in owner:
                raise ManifestError(
                    "duplicate Lean prefix %r in namespace %s: %s (%s) and %s (%s) "
                    "would define the same names"
                    % (fn.prefix, pf.lean_namespace, owner[k][0], owner[k][1],
                       pf.path, fn.key)
                )
            owner[k] = (pf.path, fn.key)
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
