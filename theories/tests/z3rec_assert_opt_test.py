"""Explicit guards in theories/z3rec.py under ``python -O``.

``solve_cnf`` and ``monotonicity`` used to assert their postconditions.
They now raise RuntimeError / ValueError / InvalidDerivationException so
the reconstruction's outer ``except Exception`` still falls back to None
or sorry.  The SAT backend is mocked; no solver is invoked.
"""

import importlib.util
import unittest
from unittest import mock

from kernel.term import Eq
from syntax.logicops import conj, disj, false, true


z3_available = importlib.util.find_spec('z3') is not None


@unittest.skipUnless(z3_available, 'z3 not installed')
class Z3RecAssertOptTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from theories import z3rec
        cls.z3rec = z3rec

    def test_solve_cnf_rejects_satisfiable(self):
        with mock.patch.object(self.z3rec.sat, 'solve_cnf',
                               return_value=('satisfiable', {})):
            with self.assertRaisesRegex(RuntimeError, 'not provable'):
                self.z3rec.solve_cnf(false)

    def test_solve_cnf_rejects_non_false_resolution(self):
        with mock.patch.object(self.z3rec.sat, 'solve_cnf',
                               return_value=('unsatisfiable', {})):
            with self.assertRaisesRegex(ValueError, 'did not derive false'):
                self.z3rec.solve_cnf(false)

    def test_sat_net_falls_back_to_none(self):
        with mock.patch.object(self.z3rec.sat, 'solve_cnf',
                               side_effect=RuntimeError('not provable')):
            self.assertIsNone(self.z3rec._sat_net(false, false))

    def test_monotonicity_rejects_head_mismatch(self):
        concl = Eq(disj(true, false), conj(true, false))
        with self.assertRaisesRegex(self.z3rec.InvalidDerivationException,
                                    'head mismatch'):
            self.z3rec.monotonicity([], concl)


if __name__ == '__main__':
    unittest.main()
