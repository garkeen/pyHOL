"""A recursive call under a binder whose body is exactly the call.

`gcd_impl_fuel` calls itself in a `bind` continuation whose argument is the
bound variable `c`.  The decrease obligation is stated as `!c. R (call c)
pat`, and `if_abs_cong_id` rewrites the cut lambda under that binder.
"""

import unittest

from core import basic
import method.stable_state as stable


class BinderCallTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        basic.load_metadata()
        basic.load_theory('gcd_impl')

    def test_gcd_impl_fuel_expands(self):
        cache = basic.theory_cache['gcd_impl']
        self.assertNotIn('gcd_impl_fuel', cache.get('fun_errors') or {})
        names = [item.name for item in cache['content']
                 if item.name.startswith('gcd_impl_fuel')
                 and item.ty == 'thm']
        self.assertEqual(len(names), 6)

    def test_gcd_impl_fuel_items_replay(self):
        content = basic.theory_cache['gcd_impl']['content']
        names = [item.name for item in content
                 if item.name.startswith('gcd_impl_fuel')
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
