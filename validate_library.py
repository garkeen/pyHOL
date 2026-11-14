"""
Every time you motherfucker run all the library test wastes lot of time!!!!!
Its expensive!!!!!
Don't fucking run this code without the permission of the user!!!!!!
"""


"""
Validate library theorems using the unified validate_theory function.
"""



import sys
import os

sys.path.insert(0, os.path.dirname(__file__))


def _has_proofs(filename):
    """Whether a theory source has a proof block to replay.

    Kept in the CLI, not in core metadata: it is only a skip filter for
    this validator and does not belong in the parser or theory cache.
    """
    from core import basic
    with open(basic.user_file(filename), encoding='utf-8') as f:
        return any(line.strip() == 'proof' for line in f)


def _parse_only(argv):
    """Parse `--only name1,name2` / `--only=name1,name2`.

    The subset runs the same validation path as the full library but
    lets development and tests exercise it without replaying all files.
    """
    only = None
    for i, arg in enumerate(argv):
        if arg == '--only' and i + 1 < len(argv):
            value = argv[i + 1]
        elif arg.startswith('--only='):
            value = arg.split('=', 1)[1]
        else:
            continue
        only = [s.strip() for s in value.split(',') if s.strip()]
    return only


def main():
    # --force: ignore .json proof-status cache, re-validate every theory
    # from its .pyhol source.  Use this after editing definitions or axioms
    # that other theories depend on, so downstream theories are re-validated
    # instead of returning stale cached results.
    force = '--force' in sys.argv
    only = _parse_only(sys.argv)

    # --selfcheck: confirm every incremental-cache hit by re-deriving the
    # line and comparing.  Restores the "every line re-derived on every
    # pass" audit property at the pre-memo replay cost; use it for an
    # audit run, not for normal development.
    from core import verify as _verify_mod
    _verify_mod.memo_selfcheck = '--selfcheck' in sys.argv

    from core import basic
    import method.stable_state  # wires the replay pipeline
    import solvers.z3wrapper  # noqa: F401 -- injects the z3 backend into
    #     the z3 oracle macro (z3_loaded / solve).  Without this the
    #     z3 method steps in stored proofs fail with "not installed".
    from core.verify import validate_theory, COMPUTATION_ORACLES

    # Computation-oracle macros admitted in library proofs (audit §7.1
    # trust set; audit line 366 "computation is oracle" debt).  The
    # canonical set lives in core/verify.py so the CLI validator and the
    # backend IDE endpoints default to the same names.
    LIBRARY_ORACLES = COMPUTATION_ORACLES

    basic.load_metadata()
    if only is not None and not only:
        print("--only requires at least one theory name")
        return 2
    if only:
        missing = [name for name in only if name not in basic.theory_cache]
        if missing:
            print("Unknown theory: %s" % ", ".join(missing))
            return 2
        # A subset run validates only the named theories.  Their imports
        # are still loaded by validate_theory when a replay needs them,
        # but are not re-judged; use the full run when the import chain
        # itself must be re-certified.
        depend_list = list(only)
    else:
        depend_list = basic.get_import_order(sorted(basic.theory_cache.keys()))

    total_ok = total_fail = total_gaps = 0
    failures = []

    for filename in depend_list:
        # CLI-local skip: no proof block means no item to replay.  Do NOT
        # preload the theory cache here: validate_theory loads a theory on
        # a miss and the early-hit path reads only metadata, status JSON
        # and source hashes.
        if not _has_proofs(filename):
            continue

        statuses, errors = validate_theory(filename, force=force,
                                           trust=LIBRARY_ORACLES)
        if not statuses:
            continue

        print("\n=== %s ===" % filename)
        sys.stdout.flush()

        for name, status in statuses.items():
            if status == 'VALID':
                total_ok += 1
                print("  OK: %s" % name)
            elif status == 'STEP_FAILED':
                total_fail += 1
                print("  FAIL: %s%s" % (name, ("  [" + errors.get(name, '') + "]") if errors.get(name) else ""))
                failures.append((filename, name, status))
            elif status == 'DEP_FAILED':
                total_gaps += 1
                print("  DEP_FAILED: %s%s" % (
                    name, ("  [" + errors.get(name, '') + "]")
                    if errors.get(name) else ""))
                failures.append((filename, name, status))
        sys.stdout.flush()

    print("\n" + "=" * 60)
    print("TOTAL: %d | OK: %d | DEP_FAILED: %d | FAIL: %d" % (
        total_ok + total_fail + total_gaps, total_ok, total_gaps, total_fail))
    if failures:
        print("\nFAILURES:")
        for fn, nm, st in failures:
            print("  [%s] %s: %s" % (st, fn, nm))


if __name__ == '__main__':
    main()
