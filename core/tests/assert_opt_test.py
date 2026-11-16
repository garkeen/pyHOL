"""Guards that must survive ``python -O``.

The audit converted trust-boundary and oracle guards from ``assert`` to
explicit ``raise AssertionError``.  Under ``-O`` a plain ``assert`` is
deleted, so every check here runs in an optimized subprocess (or is
exercised by running this module itself under ``-O``).
"""

import re
import subprocess
import sys
import textwrap
import unittest
from pathlib import Path

from syntax.logicops import true
from core.macro.z3 import Z3Macro, backend


_REPO_ROOT = Path(__file__).resolve().parents[2]


def _run_optimized(code):
    return subprocess.run(
        [sys.executable, '-O', '-c', textwrap.dedent(code)],
        cwd=str(_REPO_ROOT), capture_output=True, text=True, timeout=20)


_NAT_EVAL = '''
from kernel.term import Eq
from syntax.numeral import Nat
from theories.nat.macro import nat_eval_macro

macro = nat_eval_macro()
macro.name = 'nat_eval'
macro.eval(Eq(Nat(1), Nat(2)), [])
'''

_INT_EVAL = '''
from kernel.term import Eq
from syntax.numeral import Int
from theories.integer.macro import int_eval_macro

macro = int_eval_macro()
macro.name = 'int_eval'
macro.eval(Eq(Int(1), Int(2)), [])
'''

_REAL_EVAL = '''
from kernel.term import Eq
from syntax.numeral import Real
from theories.real.macro import real_eval_macro

macro = real_eval_macro()
macro.name = 'real_eval'
macro.eval(Eq(Real(1), Real(2)), [])
'''

_REAL_NORM = '''
from kernel.term import Eq
from syntax.numeral import Real
from theories.real.macro import real_norm_macro

macro = real_norm_macro()
macro.name = 'real_norm'
macro.eval(Eq(Real(1), Real(2)), [])
'''

_REAL_COMPARE = '''
from syntax.numeral import Real, RealType, less
from theories.real.macro import RealCompareMacro

macro = RealCompareMacro()
macro.name = 'real_compare'
macro.eval(less(RealType)(Real(2), Real(1)), [])
'''

_SYMPY = '''
from kernel.term import Eq
from syntax.numeral import Nat
from solvers.sympywrapper import SymPyMacro

macro = SymPyMacro()
macro.name = 'sympy'
macro.eval(Eq(Nat(1), Nat(2)), [])
'''

_Z3 = '''
from syntax.logicops import true
from core.macro.z3 import Z3Macro, backend

calls = []


def solve(t):
    calls.append(t)
    return False


backend.z3_loaded = True
backend.check_z3 = True
backend.solve = solve

macro = Z3Macro()
macro.name = 'z3'
try:
    macro.eval(true, [])
except AssertionError:
    print('CALLS=%d' % len(calls))
    raise
'''

_PROOFTERM = '''
from kernel.term import Eq
from syntax.numeral import Nat
from kernel.proofterm import ProofTerm

ProofTerm('nat_eval', args=Eq(Nat(1), Nat(1)))
'''

_REWR_CONV = '''
from kernel.thm import Thm
from kernel.proofterm import ProofTerm
from syntax.logicops import true
from core.conv import rewr_conv

pt = ProofTerm.atom('a', Thm(true, true))
rewr_conv(pt).get_proof_term(true)
'''


class AssertOptTest(unittest.TestCase):
    def _assert_guard_failure(self, code):
        proc = _run_optimized(code)
        msg = ("guard did not fail under -O\nstdout:\n%s\nstderr:\n%s"
               % (proc.stdout, proc.stderr))
        self.assertNotEqual(proc.returncode, 0, msg)
        self.assertIn('AssertionError', proc.stderr, msg)

    def test_nat_eval_guard_under_O(self):
        self._assert_guard_failure(_NAT_EVAL)

    def test_int_eval_guard_under_O(self):
        self._assert_guard_failure(_INT_EVAL)

    def test_real_eval_guard_under_O(self):
        self._assert_guard_failure(_REAL_EVAL)

    def test_real_norm_guard_under_O(self):
        self._assert_guard_failure(_REAL_NORM)

    def test_real_compare_guard_under_O(self):
        self._assert_guard_failure(_REAL_COMPARE)

    def test_sympy_guard_under_O(self):
        self._assert_guard_failure(_SYMPY)

    def test_z3_guard_under_O(self):
        proc = _run_optimized(_Z3)
        msg = ("z3 guard did not fail under -O\nstdout:\n%s\nstderr:\n%s"
               % (proc.stdout, proc.stderr))
        self.assertNotEqual(proc.returncode, 0, msg)
        self.assertIn('AssertionError', proc.stderr, msg)
        m = re.search(r'CALLS=(\d+)', proc.stdout)
        self.assertIsNotNone(m, msg)
        self.assertGreaterEqual(int(m.group(1)), 1, msg)

    def test_proofterm_rejects_missing_th_under_O(self):
        self._assert_guard_failure(_PROOFTERM)

    def test_rewr_conv_rejects_non_equality_under_O(self):
        self._assert_guard_failure(_REWR_CONV)


if __name__ == '__main__':
    unittest.main()
