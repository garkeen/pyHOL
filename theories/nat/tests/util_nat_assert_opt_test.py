"""Guards in theories/nat/util_nat.py survive ``python -O``.

The three functions reject impossible arguments before recursing; with a
plain ``assert`` those checks disappear under -O and n = 0 recurses
forever.  Each test exercises the guard in-process and in an optimized
subprocess (with a timeout so a missing guard fails instead of hanging).
"""

import subprocess
import sys
import textwrap
import unittest
from pathlib import Path

from theories.nat.util_nat import (
    ineq_zero_proof_term,
    ineq_one_proof_term,
    ineq_proof_term,
)


_REPO_ROOT = Path(__file__).resolve().parents[3]


def _run_optimized(code):
    return subprocess.run(
        [sys.executable, '-O', '-c', textwrap.dedent(code)],
        cwd=str(_REPO_ROOT), capture_output=True, text=True, timeout=20)


class UtilNatAssertOptTest(unittest.TestCase):
    def _assert_guard_failure(self, code, message):
        proc = _run_optimized(code)
        detail = ("guard did not fail under -O\nstdout:\n%s\nstderr:\n%s"
                  % (proc.stdout, proc.stderr))
        self.assertNotEqual(proc.returncode, 0, detail)
        self.assertIn('ValueError', proc.stderr, detail)
        self.assertIn(message, proc.stderr, detail)

    def test_ineq_zero_rejects_zero(self):
        with self.assertRaisesRegex(ValueError, 'ineq_zero_proof_term: n = 0'):
            ineq_zero_proof_term(0)
        self._assert_guard_failure('''
            from theories.nat.util_nat import ineq_zero_proof_term
            ineq_zero_proof_term(0)
        ''', 'ineq_zero_proof_term: n = 0')

    def test_ineq_one_rejects_one(self):
        with self.assertRaisesRegex(ValueError, 'ineq_one_proof_term: n = 1'):
            ineq_one_proof_term(1)
        self._assert_guard_failure('''
            from theories.nat.util_nat import ineq_one_proof_term
            ineq_one_proof_term(1)
        ''', 'ineq_one_proof_term: n = 1')

    def test_ineq_rejects_equal_arguments(self):
        with self.assertRaisesRegex(ValueError, 'ineq_proof_term: m = n'):
            ineq_proof_term(1, 1)
        self._assert_guard_failure('''
            from theories.nat.util_nat import ineq_proof_term
            ineq_proof_term(1, 1)
        ''', 'ineq_proof_term: m = n')


if __name__ == '__main__':
    unittest.main()
