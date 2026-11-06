"""The z3 macro fails honestly when no solver backend is loaded.

It must not mint an oracle theorem for a goal the solver never saw.
"""

import unittest

from syntax.logicops import true
from core.macro.z3 import Z3Macro, backend


class Z3MacroTest(unittest.TestCase):
    def testMissingBackendFails(self):
        saved = (backend.z3_loaded, backend.check_z3, backend.solve)
        try:
            backend.z3_loaded = False
            backend.check_z3 = False
            backend.solve = None
            with self.assertRaisesRegex(RuntimeError, 'Z3 is not installed'):
                Z3Macro().eval(true, [])
        finally:
            backend.z3_loaded, backend.check_z3, backend.solve = saved

    def testLoadedBackendReturnsOracle(self):
        saved = (backend.z3_loaded, backend.check_z3, backend.solve)
        try:
            backend.z3_loaded = True
            backend.check_z3 = False
            backend.solve = lambda t: True
            macro = Z3Macro()
            macro.name = 'z3'
            th = macro.eval(true, [])
            self.assertEqual(th.prop, true)
        finally:
            backend.z3_loaded, backend.check_z3, backend.solve = saved


if __name__ == '__main__':
    unittest.main()
