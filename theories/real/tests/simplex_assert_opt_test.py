"""Guards in theories/real/simplex.py survive ``python -O``.

The guards stay AssertionError because branch_and_bound re-raises
RuntimeError: turning a bad branch into a hard error would fail the whole
tree instead of skipping that branch.  Each test exercises the guard
in-process and in an optimized subprocess.
"""

import subprocess
import sys
import textwrap
import unittest
from pathlib import Path

from theories.real.simplex import Simplex


_REPO_ROOT = Path(__file__).resolve().parents[3]


def _run_optimized(code):
    return subprocess.run(
        [sys.executable, '-O', '-c', textwrap.dedent(code)],
        cwd=str(_REPO_ROOT), capture_output=True, text=True, timeout=20)


class SimplexAssertOptTest(unittest.TestCase):
    def _assert_guard_failure(self, code, message):
        proc = _run_optimized(code)
        detail = ("guard did not fail under -O\nstdout:\n%s\nstderr:\n%s"
                  % (proc.stdout, proc.stderr))
        self.assertNotEqual(proc.returncode, 0, detail)
        self.assertIn('AssertionError', proc.stderr, detail)
        self.assertIn(message, proc.stderr, detail)

    def test_add_ineq_rejects_bad_type(self):
        with self.assertRaisesRegex(AssertionError, 'expected InEquation'):
            Simplex().add_ineq('x')
        self._assert_guard_failure('''
            from theories.real.simplex import Simplex
            Simplex().add_ineq('x')
        ''', 'add_ineq: expected InEquation')

    def test_assert_upper_rejects_missing_bound(self):
        with self.assertRaisesRegex(AssertionError, 'No such variable'):
            Simplex().assert_upper('x', 1)
        self._assert_guard_failure('''
            from theories.real.simplex import Simplex
            Simplex().assert_upper('x', 1)
        ''', 'No such variable in solver')

    def test_assert_lower_rejects_missing_bound(self):
        with self.assertRaisesRegex(AssertionError, 'No such variable'):
            Simplex().assert_lower('x', 1)
        self._assert_guard_failure('''
            from theories.real.simplex import Simplex
            Simplex().assert_lower('x', 1)
        ''', 'No such variable in solver')

    def test_find_not_int_var_rejects_all_integer(self):
        with self.assertRaisesRegex(AssertionError, 'No integer!'):
            Simplex().find_not_int_var()
        self._assert_guard_failure('''
            from theories.real.simplex import Simplex
            Simplex().find_not_int_var()
        ''', 'No integer!')


if __name__ == '__main__':
    unittest.main()
