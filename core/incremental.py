"""Incremental verification: file-level dependency chain + suffix reuse.

Why this exists
===============
Re-playing a whole library on every edit is wasteful, and `--force`
throws the cache away entirely.  This module drives
`verify.validate_theory_info` over the theory DAG so that:

* a file whose source and imports are unchanged is not replayed;
* a file whose source changed replays only from its first changed item
  (suffix reuse -- see verify.validate_theory_info);
* every file importing a changed file is re-validated too (a change
  anywhere upstream invalidates this file's cache via the imports
  epoch, so no stale green survives);
* deleting a theorem drops its verdict immediately (basic.drop_status).

Data structures
===============
Nothing heavy is needed: the numbers here are tiny (tens of files,
hundreds of items per file).

* reverse import map -- `reverse_imports()`: file -> files importing it,
  built once from `basic.theory_cache[*]['imports']`;
* per-file item hash list -- `basic.theory_cache[f]['item_hashes']`,
  computed at parse time from each item's exact source block, so
  `first_diff_index` finds the first edited item in O(n) comparisons;
* imports epoch -- `imports_epoch(f)`: a hash over f's imports' names,
  each imported file's own source hash on disk, and their epochs, so a
  change to any upstream file propagates transitively without any
  per-theorem graph;
* checker epoch -- `checker_epoch()`: a hash over the verification
  stack's own source files, so editing the checker invalidates cached
  verdicts.
"""
import hashlib
import os

from core import basic


def first_diff_index(old, new):
    """Index of the first differing element of two hash lists.

    Returns len(new) when `new` is a prefix of `old` (trailing items
    deleted), and 0 when there is no cache to compare against.
    """
    if not old:
        return 0
    n = min(len(old), len(new))
    for i in range(n):
        if old[i] != new[i]:
            return i
    if len(old) == len(new):
        return n
    return n


def reverse_imports():
    """Return {file: [files that import it directly]}."""
    if not basic.theory_cache:
        basic.load_metadata()
    rev = {}
    for name, cache in basic.theory_cache.items():
        for imp in cache.get('imports', ()):
            rev.setdefault(imp, []).append(name)
    return rev


def imports_epoch(filename, _memo=None):
    """Fingerprint of everything `filename` imports, transitively.

    The fingerprint covers the import names, each imported file's source
    hash on disk, and their epochs, so an edit upstream -- not just a
    change of the import graph -- changes this value, which invalidates
    the dependent file's cache even when its own source is untouched.
    Reading the hash from disk (rather than from the loaded cache) makes
    the value identical whether only metadata or the full content of the
    import closure has been loaded.

    Deliberately does NOT include `filename`'s own source hash: the
    caller compares the own hash separately, so that a local edit can
    still reuse the unchanged prefix (suffix replay).
    """
    if _memo is None:
        _memo = {}
    if filename in _memo:
        return _memo[filename]
    cache = basic.theory_cache.get(filename)
    parts = []
    for imp in (cache.get('imports', ()) if cache else ()):
        imp_cache = basic.theory_cache.get(imp)
        imp_source = basic.source_hash(imp)
        if not imp_source:
            # Missing/unreadable file: fall back to an already loaded
            # cache entry, then to the empty string.
            imp_source = (imp_cache.get('source_hash') if imp_cache else None) or ''
        parts.append('%s:%s:%s' % (imp, imp_source, imports_epoch(imp, _memo)))
    value = hashlib.sha1('|'.join(parts).encode('utf-8')).hexdigest()
    _memo[filename] = value
    return value


# Directories whose Python sources determine a proof verdict.  A status
# cache is only reusable when this stack is unchanged: editing the
# verifier, a generator, a tactic, a macro or a term routine must not
# preserve an old VALID result.  Test modules are excluded (they do not
# affect a verdict and would make routine test edits stall the cache).
_CHECKER_DIRS = ('core', 'kernel', 'method', 'tactic', 'syntax',
                 'theories', 'solvers', 'util')

_checker_epoch_cache = None


def _checker_files(root):
    """Sorted relative paths of the verification stack's .py files."""
    res = []
    for top in _CHECKER_DIRS:
        base = os.path.join(root, top)
        if not os.path.isdir(base):
            continue
        for dirpath, dirnames, filenames in os.walk(base):
            dirnames[:] = sorted(d for d in dirnames
                                 if d not in ('tests', '__pycache__'))
            for fname in sorted(filenames):
                if not fname.endswith('.py'):
                    continue
                path = os.path.join(dirpath, fname)
                rel = os.path.relpath(path, root).replace(os.sep, '/')
                res.append(rel)
    return sorted(res)


def checker_epoch():
    """SHA1 fingerprint of the verification stack's source files.

    The value hashes file contents, so it is stable across processes.
    The result is cached on (path, mtime_ns, size) for each file; a
    missing file contributes empty content instead of raising.
    """
    global _checker_epoch_cache
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    entries = []
    for rel in _checker_files(root):
        path = os.path.join(root, *rel.split('/'))
        try:
            st = os.stat(path)
            entries.append((rel, path, (rel, st.st_mtime_ns, st.st_size)))
        except OSError:
            entries.append((rel, path, (rel, 0, 0)))

    key = tuple(entry[2] for entry in entries)
    if _checker_epoch_cache is not None and _checker_epoch_cache[0] == key:
        return _checker_epoch_cache[1]

    records = []
    for rel, path, _stat_key in entries:
        try:
            with open(path, 'rb') as f:
                source = f.read()
        except OSError:
            source = b''
        records.append('%s:%s' % (rel, hashlib.sha1(source).hexdigest()))
    value = hashlib.sha1('|'.join(records).encode('utf-8')).hexdigest()
    _checker_epoch_cache = (key, value)
    return value


def validate_incremental(filenames=None, *, trust=frozenset(), force=False,
                         report=None):
    """Validate `filenames` (default: the whole library) incrementally.

    Validates in import order, and pushes in every file that imports a
    file whose verdict changed, so downstream caches never go stale.

    report -- optional callable(file, reused, start, changed) for
    progress output.

    Returns {file: (statuses, errors)} for everything validated.
    """
    from core import verify

    if not basic.theory_cache:
        basic.load_metadata()
    if filenames is None:
        filenames = sorted(basic.theory_cache.keys())

    order = basic.get_import_order(list(filenames))
    rev = reverse_imports()
    queued = set(order)
    queue = list(order)
    results = {}
    changed_files = set()

    while queue:
        name = queue.pop(0)
        prev = dict(basic.load_status_data(name).get('theorems', {}))
        statuses, errors, info = verify.validate_theory_info(
            name, force=force, trust=trust)
        results[name] = (statuses, errors)
        changed = statuses != prev
        if changed:
            changed_files.add(name)
        if report is not None:
            report(name, info['reused'], info['start'], changed)
        if changed:
            for dep in rev.get(name, ()):
                if dep not in queued:
                    queued.add(dep)
                    queue.append(dep)

    if report is not None:
        report('__done__', False, 0, changed_files)
    return results
