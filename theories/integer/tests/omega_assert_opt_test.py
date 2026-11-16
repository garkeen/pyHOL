"""Guards in theories/integer/omega.py survive ``python -O``.

``ineq_mul_const`` must reject a zero coefficient and ``gcd_pt`` must
reject a gcd that does not exceed one; both are explicit ValueErrors so
``omega_solve`` can wrap them in TacticException.  Each test exercises
the guard in-process and in an optimized subprocess.
"""

import subprocess
import sys
import textwrap
import unittest
from pathlib import Path

from kernel.proofterm import ProofTerm
from kernel.term import Var
from syntax.numeral import Int, IntType, less_eq
from theories.integer.omega import OmegaHOL


_REPO_ROOT = Path(__file__).resolve().parents[3]


def _run_optimized(code):
    return subprocess.run(
        [sys.executable, '-O', '-c', textwrap.dedent(code)],
        cwd=str(_REPO_ROOT), capture_output=True, text=True, timeout=20)


def _gcd_one_proof_term():
    x, y = Var('x', IntType), Var('y', IntType)
    return [x, y], ProofTerm.assume(
        less_eq(IntType)(Int(0), Int(2) * x + Int(3) * y + Int(4)))


class OmegaAssertOptTest(unittest.TestCase):
    def _assert_guard_failure(self, code, message):
        proc = _run_optimized(code)
        detail = ("guard did not fail under -O\nstdout:\n%s\nstderr:\n%s"
                  % (proc.stdout, proc.stderr))
        self.assertNotEqual(proc.returncode, 0, detail)
        self.assertIn('ValueError', proc.stderr, detail)
        self.assertIn(message, proc.stderr, detail)

    def test_ineq_mul_const_rejects_zero(self):
        # real_combine_pt reaches ineq_mul_const before touching either
        # proof term, so no solver state is needed for this guard.
        with self.assertRaisesRegex(ValueError, 'zero coefficient'):
            OmegaHOL.real_combine_pt(None, None, None, 0, 1)
        self._assert_guard_failure('''
            from theories.integer.omega import OmegaHOL
            OmegaHOL.real_combine_pt(None, None, None, 0, 1)
        ''', 'ineq_mul_const: zero coefficient')

    def test_gcd_pt_rejects_gcd_one(self):
        vars_, pt = _gcd_one_proof_term()
        with self.assertRaisesRegex(ValueError, 'gcd must exceed 1'):
            object.__new__(OmegaHOL).gcd_pt(vars_, pt)
        self._assert_guard_failure('''
            from kernel.proofterm import ProofTerm
            from kernel.term import Var
            from syntax.numeral import Int, IntType, less_eq
            from theories.integer.omega import OmegaHOL

            x, y = Var('x', IntType), Var('y', IntType)
            pt = ProofTerm.assume(
                less_eq(IntType)(Int(0), Int(2) * x + Int(3) * y + Int(4)))
            object.__new__(OmegaHOL).gcd_pt([x, y], pt)
        ''', 'gcd_pt: gcd must exceed 1')


if __name__ == '__main__':
    unittest.main()
