# Tests for the list_swap lemmas in the arrays_ex theory.

"""Active: arrays_ex replays the list_update helpers and the two swap lemmas
as VALID.

Passive: both swap lemmas carry the two index bounds as premises.  Closing a
bare `mset`/`set` equality directly with `accept` must fail and must leave the
gap count unchanged.
"""

import unittest

from kernel import theory
from core import basic
from core.verify import validate_theory, COMPUTATION_ORACLES


LEMMAS = ['length_list_update_nth', 'nth_list_update_nth',
          'mset_list_swap', 'set_list_swap']

EXPECTED = {
    'mset_list_swap':
        '?i < length ?xs --> ?j < length ?xs --> '
        'mset (list_swap ?xs ?i ?j) = mset ?xs',
    'set_list_swap':
        '?i < length ?xs --> ?j < length ?xs --> '
        'set (list_swap ?xs ?i ?j) = set ?xs',
}


class ListSwapTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import method.stable_state  # noqa: F401  wires the replay pipeline
        basic.load_metadata()
        basic.load_theory('arrays_ex')

    def testLemmasValidate(self):
        for fn in basic.get_import_order(['arrays_ex']):
            basic.load_theory_cache(fn)
        statuses, errors = validate_theory('arrays_ex', force=False,
                                           trust=COMPUTATION_ORACLES)
        for name in LEMMAS:
            self.assertEqual(statuses.get(name), 'VALID',
                             '%s: %s' % (name, errors.get(name)))

    def testLemmasPresent(self):
        for name in LEMMAS:
            self.assertIsNotNone(theory.get_theorem(name),
                                 'missing theorem %s' % name)

    def testLemmaStatements(self):
        for name, prop in EXPECTED.items():
            self.assertEqual(str(theory.get_theorem(name).prop), prop, name)

    def testSwapNeedsLengthPremises(self):
        from repl.repl import Repl
        cases = [
            ('mset_list_swap', 'mset (list_swap xs i j) = mset xs'),
            ('set_list_swap', 'set (list_swap xs i j) = set xs'),
        ]
        for name, prop in cases:
            repl = Repl()
            repl.cmd_theory('arrays_ex')
            for nm, ty in [('xs', "'a list"), ('i', 'nat'), ('j', 'nat')]:
                repl.cmd_var('%s %s' % (nm, ty))
            repl.cmd_goal(prop)
            gaps_before = repl.sps.num_gaps
            repl.run_line('accept %s goal=0' % name)
            self.assertTrue(repl.failed, name)
            self.assertEqual(repl.sps.num_gaps, gaps_before, name)


if __name__ == '__main__':
    unittest.main()
