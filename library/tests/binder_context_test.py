"""Recursive calls whose decrease obligation lives under a binder context.

`rbt_insert_fuel` calls itself under a `bind` continuation in a context
that depends on the bound variable (the non-direct single-binder case),
and `btree_combine_fuel` does so under two nested continuations, with the
call depending on both.  Their generated definition theorems are the
regression for the higher-order context matcher and for
`if_abs_cong_dep` / `if_abs_cong_dep2`.
"""

import unittest

from core import basic
import method.stable_state as stable


def replay_item(content, name):
    item = next(item for item in content if item.name == name)
    state = stable.StableProofState.create(
        item.prop, dict(item.vars) if item.vars else {})
    for step in item.steps:
        assert state.apply_method_dict(step), '%s: %s' % (name, step)
    return state.num_gaps


class BinderContextTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        basic.load_metadata()
        basic.load_theory('rbtree_impl')

    def test_functions_expand(self):
        errors = basic.theory_cache['rbtree_impl'].get('fun_errors') or {}
        self.assertNotIn('rbt_insert_fuel', errors)
        self.assertNotIn('rbt_search_fuel', errors)
        self.assertNotIn('btree_combine_fuel', errors)

    def test_non_direct_single_binder(self):
        content = basic.theory_cache['rbtree_impl']['content']
        for name in ('rbt_insert_fuel_def_2', 'rbt_search_fuel_def_2'):
            self.assertEqual(replay_item(content, name), 0, name)

    def test_two_nested_binders(self):
        content = basic.theory_cache['rbtree_impl']['content']
        self.assertEqual(
            replay_item(content, 'btree_combine_fuel_def_2'), 0)


if __name__ == '__main__':
    unittest.main()
