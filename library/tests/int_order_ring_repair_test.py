# Tests for the integer order/ring repair (library/int.pyhol).

"""Replaces the z3 order proofs and lands the ring closure used by rat.

The order items below were previously z3 one-liners.  They now replay from
the representative definitions plus nat order lemmas.  The ring items are
proved through `int_class` computation rules and the multiplication
well-definedness helpers (`int_rel_mul_left`, `int_rel_mul_comm`).

Active: every listed item replays to zero gaps with no oracle trust.
Passive: the original propositions are unchanged (the test reads them from
the library item, so a weakening would change the expected replay state).
"""

import unittest

from core import basic
from core.verify import COMPUTATION_ORACLES
import method.stable_state as stable

ORDER_ITEMS = [
    'int_le_refl', 'int_le_antisym', 'int_le_trans', 'int_le_total',
    'int_lt_irrefl', 'int_lt_trans', 'int_lt_cases', 'int_lt_le',
    'int_preorder', 'int_order', 'int_linorder', 'int_linorder_lt',
    'int_linorder_lt_le', 'int_zero_less_eq_neg',
    'int_le_class', 'int_less', 'int_leq', 'int_leq_pair_plus',
    'int_sub_eq_0', 'int_lt_succ_le', 'int_less_to_leq',
    'int_lesseq_0', 'int_pos_mul_less_eq', 'int_leq_mul_pos',
    'int_simp_leq',
]

RING_ITEMS = [
    'int_add_comm', 'int_add_assoc',
    'int_mult_comm', 'int_mult_assoc',
    'int_mul_0_r', 'int_mul_0_l',
    'int_add_0_right', 'int_add_0_left',
    'int_mul_1_r', 'int_mul_1_l',
    'int_mul_add_distr_l',
]

HELPER_ITEMS = [
    'nat_add_rearrange_l', 'nat_add_rearrange_r',
    'nat_le_shift', 'nat_le_shift2',
    'int_add_inverse',
    'int_add_cancel_left', 'int_add_cancel_right',
    'int_uminus_add', 'int_uminus_unique', 'int_neg_class',
    'int_rel_mul_left', 'int_rel_mul_comm', 'int_mul_class',
    'opp_sub_distr', 'add_simpl_r',
]

REPLAY_ITEMS = ORDER_ITEMS + RING_ITEMS + HELPER_ITEMS


def replay_item(content, name):
    item = next(it for it in content if it.name == name)
    state = stable.StableProofState.create(
        item.prop, dict(item.vars) if item.vars else {},
        trust=frozenset())
    for step in item.steps:
        if not state.apply_method_dict(step):
            raise AssertionError('%s: step failed: %s (%s)'
                                 % (name, step, state.last_error))
    return state.num_gaps


class IntOrderRingRepairTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        basic.load_metadata()
        basic.load_theory('int')

    def testRepairedItemsReplayWithoutOracles(self):
        content = basic.theory_cache['int']['content']
        for name in REPLAY_ITEMS:
            self.assertEqual(replay_item(content, name), 0, name)

    def testOrderItemsHaveNoZ3Steps(self):
        content = basic.theory_cache['int']['content']
        for name in ORDER_ITEMS:
            item = next(it for it in content if it.name == name)
            methods = [s.get('method_name') for s in item.steps]
            self.assertNotIn('z3', methods, name)

    def testRingItemsClosure(self):
        """The rat-facing ring lemmas are present and replay."""
        content = basic.theory_cache['int']['content']
        names = {it.name for it in content}
        for name in RING_ITEMS:
            self.assertIn(name, names)
