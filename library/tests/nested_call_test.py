"""Recursive calls nested inside another call's arguments.

`quicksort_fuel` calls itself with a list argument that is itself the result
of a recursive call.  Both calls need a decrease obligation, and the inner
one has to be rewritten first: `cut_def` turns the inner `g` into the
internal fixed-point name, and only then does the outer argument tuple match
its obligation.
"""

import unittest

from core import basic
import method.stable_state as stable


class NestedCallTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        basic.load_metadata()
        basic.load_theory('quicksort')

    def test_quicksort_fuel_expands(self):
        cache = basic.theory_cache['quicksort']
        self.assertNotIn('quicksort_fuel', cache.get('fun_errors') or {})
        names = [item.name for item in cache['content']
                 if item.name.startswith('quicksort_fuel')
                 and item.ty == 'thm']
        self.assertEqual(len(names), 7)

    def test_quicksort_fuel_items_replay(self):
        content = basic.theory_cache['quicksort']['content']
        names = [item.name for item in content
                 if item.name.startswith('quicksort_fuel')
                 and item.ty == 'thm']
        for name in names:
            item = next(item for item in content if item.name == name)
            state = stable.StableProofState.create(
                item.prop, dict(item.vars) if item.vars else {})
            for step in item.steps:
                self.assertTrue(state.apply_method_dict(step),
                                '%s: %s' % (name, step))
            self.assertEqual(state.num_gaps, 0)


if __name__ == '__main__':
    unittest.main()
