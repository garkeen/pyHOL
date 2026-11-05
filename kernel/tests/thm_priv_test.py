# Locks down private Thm construction.
#
# The trust boundary: the 15 primitive rules plus the 3 assumption rules
# (sorry / axiom / oracle) are the only ways to create a theorem from
# nothing. Production code outside kernel/ must not call Thm(...)
# directly:
#
#   - open goals go through tactic.goal.Goal (which uses Thm.sorry
#     internally), or through the syntax front door for Thm.sorry
#     (syntax sits below tactic and must not import tactic.goal);
#   - axiom loading goes through core.defcheck.mk_axiom (which uses
#     Thm.axiom internally);
#   - level-0 macro eval goes through kernel.thm.oracle_thm (a named
#     hole);
#   - everything else goes through ProofTerm and takes .th, or reuses
#     an existing Thm.
#
# The whitelist is empty. tests/ (which construct expected values) and
# kernel/ (inside the boundary) are exempt.

import ast
import io
import os
import unittest

KERNEL_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOT = os.path.dirname(KERNEL_DIR)

SKIP_DIRS = {'__pycache__', '.cache', '.pytest_cache', '.git', 'build', 'dist'}


def raw_thm_call_lines(path):
    """Line numbers of raw Thm(...) constructor calls in the file.

    Named constructors (Thm.sorry / Thm.axiom / Thm.assume / ...) are
    Attribute calls and pass; only the bare Name call Thm(...) is the
    privatized entry."""
    tree = ast.parse(io.open(path, encoding='utf-8').read())
    lines = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) \
                and node.func.id == 'Thm':
            lines.append(node.lineno)
    return lines


class ThmPrivatizationTest(unittest.TestCase):
    def testNoRawThmConstructionOutsideKernel(self):
        """No raw Thm(...) constructor call outside kernel/ production
        code: the rule set is closed at 15 primitives + 3 hole
        constructors, and the lint makes the naming convention a
        construction requirement."""
        offenders = []
        for dirpath, dirnames, filenames in os.walk(ROOT):
            rel_dir = os.path.relpath(dirpath, ROOT).replace(os.sep, '/')
            if rel_dir == 'kernel' or rel_dir.startswith('kernel/'):
                # Inside the wall: skip the whole subtree.
                dirnames[:] = []
                continue
            # tests/ dirs are assertion harnesses, not production logic.
            if rel_dir == 'tests' or rel_dir.endswith('/tests') \
                    or '/tests/' in rel_dir + '/':
                dirnames[:] = []
                continue
            dirnames[:] = [d for d in dirnames if d not in SKIP_DIRS
                           and not d.startswith('.')]
            for fn in filenames:
                if not fn.endswith('.py'):
                    continue
                path = os.path.join(dirpath, fn)
                lines = raw_thm_call_lines(path)
                if lines:
                    rel = os.path.relpath(path, ROOT).replace(os.sep, '/')
                    offenders.append('%s: lines %s' % (rel, lines))
        self.assertEqual(offenders, [])


if __name__ == "__main__":
    unittest.main()
