# Tests for the integer representation fix (library/int.pyhol).

"""The integer quotient gets a representative that is a member of its class.

`int_rep` used to be `THE p. dest_int x p`; the class of a pair is never a
singleton, so the definite description was unconstrained.  It now uses
`SOME`, i.e. plain choice over the (nonempty) class.  The lemmas below make
the representative usable: it belongs to the class, it is related to the
pair it was built from, and every integer is the class of its
representative.

Active: the representation lemmas replay with no gaps; every integer is the
class of its representative (`int_class_rep`), which is what makes the
arithmetic laws reducible to natural-number arithmetic.
Passive: the representative is not the old `THE`-based selection.
"""

import unittest

from core import basic
from core.verify import COMPUTATION_ORACLES
import method.stable_state as stable

REPRESENTATION_ITEMS = [
    'int_rel_refl', 'int_rel_sym', 'int_rel_trans',
    'int_rep_class', 'int_class_nonempty', 'int_rep_mem',
    'int_class_rel', 'int_dest_class', 'int_rep_class_rel',
    'int_class_inj', 'int_class_eq', 'int_class_rep',
    'int_class_induct', 'int_zero_class', 'int_one_class',
    'int_add_class',
]


def replay_item(content, name):
    item = next(it for it in content if it.name == name)
    state = stable.StableProofState.create(
        item.prop, dict(item.vars) if item.vars else {},
        trust=COMPUTATION_ORACLES)
    for step in item.steps:
        if not state.apply_method_dict(step):
            raise AssertionError('%s: step failed: %s (%s)'
                                 % (name, step, state.last_error))
    return state.num_gaps


class IntRepresentationTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        basic.load_metadata()
        basic.load_theory('int')

    def testRepresentationReplays(self):
        content = basic.theory_cache['int']['content']
        for name in REPRESENTATION_ITEMS:
            self.assertEqual(replay_item(content, name), 0, name)

    def testRepresentativeIsChoiceBased(self):
        """`int_rep` is the `SOME` selection, not the old `THE` selection."""
        from kernel import theory
        from syntax.settings import global_setting
        with global_setting(unicode=False):
            prop = str(theory.get_theorem('int_rep_def').prop)
        self.assertIn('SOME', prop)
        self.assertNotIn('THE', prop)

    def testRepresentativeIsAMember(self):
        """A representative of a value satisfies the class predicate."""
        from kernel import theory
        self.assertIsNotNone(theory.get_theorem('int_rep_mem'))
        self.assertIsNotNone(theory.get_theorem('int_class_rep'))

    def testAdditionOnClasses(self):
        """Addition is componentwise on class representatives."""
        from kernel import theory
        th = theory.get_theorem('int_add_class')
        self.assertIsNotNone(th)
        from syntax.settings import global_setting
        with global_setting(unicode=False):
            prop = str(th.prop)
        self.assertIn('int_class', prop)
        self.assertIn('+', prop)


if __name__ == '__main__':
    unittest.main()
