# Locks down the util/ split.
#
# util/ is for pure tools (name / typecheck / unionfind) and is a legal
# partner of kernel: it must not depend on any project module. Term
# helpers (function/list/set/string constructors) moved to syntax/;
# polynomial helpers (poly, used by nat/real/integer) moved to
# theories/poly.py. This test pins the boundary: no file under util/ may
# import kernel/syntax/theories/core/method/solvers.
#
# The whitelist is empty. util/tests is the assertion fixture and is
# not scanned.

import ast
import io
import os
import unittest

UTIL_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOT = os.path.dirname(UTIL_DIR)

FORBIDDEN = ('kernel', 'syntax', 'theories', 'core', 'method', 'solvers')


def imports_of(path):
    tree = ast.parse(io.open(path, encoding='utf-8').read())
    mods = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            mods.update(a.name for a in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module:
            mods.add(node.module)
    return mods


class UtilPurityTest(unittest.TestCase):
    def testUtilDoesNotImportProjectModules(self):
        """util/ must not import kernel/syntax/theories/core/method/solvers
        (audit §9.4: the 5 term-tool files were sunk out; util is now pure
        structure tools, the kernel's only legal project partner)."""
        offenders = []
        for dirpath, _, filenames in os.walk(UTIL_DIR):
            if os.path.basename(dirpath) in ('tests', '__pycache__'):
                continue
            for fn in filenames:
                if not fn.endswith('.py'):
                    continue
                path = os.path.join(dirpath, fn)
                mods = imports_of(path)
                bad = [m for m in mods
                       if any(m == p or m.startswith(p + '.') for p in FORBIDDEN)]
                if bad:
                    rel = os.path.relpath(path, ROOT).replace(os.sep, '/')
                    offenders.append('%s: %s' % (rel, bad))
        self.assertEqual(offenders, [])


if __name__ == "__main__":
    unittest.main()
