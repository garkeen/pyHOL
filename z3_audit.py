"""Static audit of explicit z3 steps in the .pyhol library.

This script never imports or injects the z3 solver backend.  It only scans
the library sources for lines whose first token is the explicit backward
step `← z3`, so it can be used as a repeatable gate while those steps are
replaced by hand-written proofs.
"""

import argparse
import re
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parent
LIBRARY = ROOT / "library"

# An explicit step line starts with the backward arrow and the macro name.
# Matching a prose mention, a variable named z3, or `← z3foo` must not count.
Z3_STEP = re.compile(r"^\s*←\s*z3(?=\s|$)")


def count_z3_steps(text):
    """Return the number of explicit z3 steps in one source string."""
    return sum(1 for line in text.splitlines() if Z3_STEP.match(line))


def scan_file(path):
    """Return the number of explicit z3 steps in one .pyhol file."""
    return count_z3_steps(Path(path).read_text(encoding="utf-8"))


def scan_files(paths):
    """Return (path, count) pairs in input order."""
    return [(Path(path), scan_file(path)) for path in paths]


def library_files():
    """Return the library sources in stable order."""
    return sorted(LIBRARY.glob("*.pyhol"))


def resolve_file(raw):
    """Resolve a theory name, relative path, or absolute path."""
    path = Path(raw)
    candidates = [path] if path.is_absolute() else [
        Path.cwd() / path,
        ROOT / path,
    ]
    expanded = []
    for candidate in candidates:
        expanded.append(candidate)
        if not candidate.suffix:
            expanded.append(candidate.with_suffix(".pyhol"))
    if not path.is_absolute() and len(path.parts) == 1:
        expanded.append(LIBRARY / (raw + ".pyhol"))
    for candidate in expanded:
        if candidate.is_file():
            return candidate.resolve()
    raise FileNotFoundError("no such .pyhol file: %s" % raw)


def display_path(path):
    """Render a path relative to the repository when possible."""
    try:
        return path.resolve().relative_to(ROOT).as_posix()
    except ValueError:
        return str(path)


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Count explicit z3 steps in library/*.pyhol.")
    parser.add_argument(
        "--check", action="store_true",
        help="exit 1 when any explicit z3 step remains, 0 otherwise")
    parser.add_argument(
        "--file", action="append", metavar="FILE",
        help=("limit the scan to one file (a theory name or a path); "
              "repeatable"))
    args = parser.parse_args(argv)

    try:
        paths = ([resolve_file(name) for name in args.file]
                 if args.file else library_files())
    except FileNotFoundError as exc:
        print("error: %s" % exc, file=sys.stderr)
        return 2

    results = scan_files(paths)
    show_zero = bool(args.file)
    for path, count in results:
        if count or show_zero:
            print("%s: %d" % (display_path(path), count))

    total = sum(count for _, count in results)
    files_with_steps = sum(1 for _, count in results if count)
    print("TOTAL: %d z3 step(s) in %d file(s) with steps (%d scanned)"
          % (total, files_with_steps, len(results)))

    if args.check:
        if total:
            print("FAIL: explicit z3 steps remain")
            return 1
        print("OK: no explicit z3 steps")
    return 0


if __name__ == "__main__":
    sys.exit(main())
