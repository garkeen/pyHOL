# Author: Bohua Zhan
# Regression test for integer macro registration:
#
#   The integer macros moved from conv.py to macro.py. Registration is
#   by decorator at import time -- this test guards against the move
#   dropping a registration, and against conv.py re-growing macros.

import unittest

from core import basic, context
from kernel.theory import global_macros
from theories.integer import macro as integer_macro


INTEGER_MACROS = [
    'int_norm',
    'int_eval',
    'int_eq_macro',
    'int_ineq',
    'int_ineq_mul_const',
    'int_const_ineq',
    'int_multiple_ineq_equiv',
    'omega_norm_int_ineq',
    'int_eq_comparison',
]


class IntegerMacroRegistrationTest(unittest.TestCase):
    def testAllRegistered(self):
        import theories.integer  # noqa: F401  (triggers registration)
        missing = [name for name in INTEGER_MACROS if name not in global_macros]
        self.assertEqual(missing, [])

    def testIntNormReusesNormalizationForCanEvalAndProof(self):
        """can_eval and get_proof_term normalize the same two terms once."""
        basic.load_theory('int')
        context.set_context('int')
        real_conv = integer_macro.int_norm_conv
        calls = []

        class CountingConv(real_conv):
            def get_proof_term(self, t):
                calls.append(t)
                return super().get_proof_term(t)

        integer_macro.int_norm_conv = lambda: CountingConv()
        try:
            macro = integer_macro.int_norm_macro()
            goal = context.parse_term('(1::int) + 2 = 3')
            self.assertTrue(macro.can_eval(goal))
            pt = macro.get_proof_term(goal, [])
        finally:
            integer_macro.int_norm_conv = real_conv
        self.assertEqual(len(calls), 2)
        self.assertEqual(pt.prop, goal)

    def testConvHasNoMacros(self):
        """conv.py must not define Macro subclasses."""
        import theories.integer.conv as integer_conv
        from kernel.macro import Macro
        for name in dir(integer_conv):
            obj = getattr(integer_conv, name)
            if isinstance(obj, type) and issubclass(obj, Macro):
                self.fail("conv.py defines macro class: %s" % name)


if __name__ == "__main__":
    unittest.main()
