"""Regression for the size induction of a datatype with a non-recursive
constructor argument.

`var_type` has `Para v x`: the subterm relation binds `x` existentially,
and the induction branch's equality is an instance of that existential.
The proof template used to treat only the literal equality as already
closed and then addressed a goal the rewriter had closed.
"""

import unittest

from core import basic
import method.stable_state as stable


class SizeInductTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        basic.load_metadata()
        basic.load_theory('gcl')

    def test_var_type_size_induct_replays(self):
        item = next(
            item for item in basic.theory_cache['gcl']['content']
            if item.name == 'var_type_size_induct')
        state = stable.StableProofState.create(
            item.prop, dict(item.vars) if item.vars else {})
        for step in item.steps:
            self.assertTrue(state.apply_method_dict(step),
                            'replay failed at %s' % step)
        self.assertEqual(state.num_gaps, 0)
