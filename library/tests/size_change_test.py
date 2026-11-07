"""`size_change`: an explicit opt-in to the measure/size termination search.

The recursive call is two constructors down, so the structural check alone
would reject it; the measure search proves `n < Suc (Suc n)` and the
generated equations/induction rule replay.
"""

import unittest

from core import basic
from core import items
import method.stable_state as stable


class SizeChangeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        basic.load_metadata()
        basic.load_theory('wfrec_example')

    def test_size_change_replays(self):
        basic.load_theory('wfrec_example')
        for name in ('sc_drop_def_1', 'sc_drop_def_2', 'sc_drop_def_3',
                     'sc_drop_rel_wf', 'sc_drop_induct'):
            item = next(
                item for item in basic.theory_cache['wfrec_example']['content']
                if item.name == name)
            state = stable.StableProofState.create(
                item.prop, dict(item.vars) if item.vars else {})
            for step in item.steps:
                self.assertTrue(state.apply_method_dict(step),
                                '%s: %s' % (name, step))
            self.assertEqual(state.num_gaps, 0)

    def test_size_change_rejects_explicit_measure(self):
        basic.load_theory('nat')
        item = items.parse_item({
            'name': 'sc_bad', 'type': 'nat => nat',
            'size_change': [''],
            'measure': ['"%n. n"'],
            'rules': [
                {'prop': 'sc_bad 0 = 0'},
                {'prop': 'sc_bad (Suc n) = sc_bad n'},
            ],
            'ty': 'def.ind',
        })
        self.assertIsNotNone(item.error)
        self.assertIn('cannot be combined', str(item.error))
