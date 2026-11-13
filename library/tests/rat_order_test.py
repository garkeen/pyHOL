# Tests for the order instances of the rationals (library/rat.pyhol).

"""Rational order built on a representation whose quotient laws are provable.

`rat_rel` is a total equivalence relation whose zero class collects every
pair with a zero denominator; `rat_rep` selects the normal form of a class
member, so every representative has a positive denominator.  The cross
multiplication comparison then inherits the integer order.

Active: the five order instance theorems (`preorder`, `order`, `linorder`,
`linorder_lt`, `linorder_lt_le`) and the representation lemmas they rest on
replay with no gaps; the pairs with a zero denominator belong to the zero
class.
Passive: the representative is no longer the `THE`-based selection, which
did not pick an element of the class.
"""

import unittest

from core import basic
from core.verify import COMPUTATION_ORACLES
import method.stable_state as stable

INT_SUPPORT_ITEMS = [
    'int_zero_le_one', 'int_nonneg_add_one', 'int_pos_add_one',
    'nat_to_int_nonneg', 'nat_to_int_pos', 'nat_to_int_one',
    'int_lt_to_gt', 'int_cross_le', 'int_cross_eq',
]

REPRESENTATION_ITEMS = [
    'rat_norm_snd_ne_zero', 'rat_norm_denom_gt', 'rat_norm_id',
    'rat_norm_idem', 'rat_norm_rep', 'rat_norm_zero',
    'rat_rel_refl', 'rat_rel_sym', 'rat_rel_trans', 'rat_rel_norm_self',
    'rat_rel_zero_iff', 'rat_class_rel_eq',
    'rat_rep_class', 'rat_eq_class', 'rat_eq_of_rel',
    'rat_rep_nonempty', 'rat_rep_chosen', 'rat_rep_mem',
    'rat_rep_snd_ne_zero', 'rat_rep_denom_pos', 'rat_rep_denom_gt',
]

STRICT_ITEMS = [
    'rat_lt_imp_le', 'rat_lt_imp_neq', 'rat_lt_irrefl', 'rat_lt_or_eq',
    'rat_lt_trans', 'rat_le_of_not_le', 'rat_lt_cases_neq', 'rat_lt_cases',
]

ORDER_INSTANCE_ITEMS = [
    'rat_preorder', 'rat_order', 'rat_linorder',
    'rat_linorder_lt', 'rat_linorder_lt_le',
]

RING_FIELD_ITEMS = [
    'rat_add_assoc', 'rat_add_comm', 'rat_mult_assoc', 'rat_mult_comm',
    'rat_mult_inverse', 'rat_inverse_mult', 'rat_inverse_inverse',
    'rat_inverse_zero', 'rat_divide_mult', 'rat_divide_self',
    'rat_divide_mult_cancel', 'rat_divide_zero', 'rat_zero_divide',
]

RING_HELPER_ITEMS = [
    'nat_to_int_add', 'nat_to_int_mult', 'nat_to_int_class', 'of_nat_nat_to_int',
    'int_of_nat_or_neg', 'int_neg_of_nat_ne_zero', 'rat_rep_fst_ne_zero',
    'rat_le_rep_congr_forward', 'rat_le_rep_congr_backward', 'rat_le_rep_congr',
    'nat_mult_neq_zero', 'rat_rel_iff', 'rat_rel_imp', 'rat_rel_intro',
    'rat_dest_class', 'rat_rep_class_rel', 'rat_class_rep',
    'rat_add_pair_snd_neq', 'rat_mult_pair_snd_neq',
    'rat_add_class', 'rat_mult_class', 'rat_add_class_assoc', 'rat_mult_class_assoc',
    'rat_mult_one_rep', 'rat_mul_1_r', 'rat_mul_1_l',
    'rat_mult_zero_rep', 'rat_mul_0_r',
    'rat_inverse_unique', 'rat_inverse_candidate_pos', 'rat_inverse_candidate_neg',
    'rat_inverse_candidate_neg_of_nat',
    'rat_class_inj', 'rat_one_ne_zero', 'rat_inverse_ne_zero', 'rat_mult_ne_zero',
    'rat_rel_add', 'rat_rel_mult', 'rat_rel_neg',
]

ZERO_CLASS_STEPS = [
    u'\u2190 rewrite rat_rel_zero_iff sym=false goal=0',
    u'\u2190 rewrite rat_norm_def goal=1',
    u'\u2190 rewrite snd_def_1 goal=2',
    u'cut "0 = (0::nat)" goal=3',
    u'\u2190 rule eq_refl goal=4',
    u'\u2190 rewrite if_p goal=3 facts=[4]',
    u'\u2190 rewrite fst_def_1 goal=5',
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


class RatOrderTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        basic.load_metadata()
        basic.load_theory('rat')

    def replay_all(self, names):
        content = basic.theory_cache['rat']['content']
        for name in names:
            self.assertEqual(replay_item(content, name), 0, name)

    def testIntegerSupportReplays(self):
        self.replay_all(INT_SUPPORT_ITEMS)

    def testRepresentationReplays(self):
        self.replay_all(REPRESENTATION_ITEMS)

    def testStrictOrderReplays(self):
        self.replay_all(STRICT_ITEMS)

    def testOrderInstancesReplay(self):
        self.replay_all(ORDER_INSTANCE_ITEMS)

    def testRingFieldReplay(self):
        self.replay_all(RING_HELPER_ITEMS + RING_FIELD_ITEMS)

    def testStatementsPresent(self):
        from kernel import theory
        for name in ORDER_INSTANCE_ITEMS:
            self.assertIsNotNone(theory.get_theorem(name), name)

    def testRepresentativeUsesNormalForm(self):
        """`rat_rep` picks a normal-form class member, not a `THE` selection."""
        from kernel import theory
        from syntax.settings import global_setting
        with global_setting(unicode=False):
            prop = str(theory.get_theorem('rat_rep_def').prop)
        self.assertIn('rat_norm', prop)
        self.assertNotIn('THE', prop)

    def testZeroDenominatorPairIsZero(self):
        """A pair with a zero denominator belongs to the class of zero.

        The old relation only related positive-denominator pairs, so this
        class was empty and `rat_rep` had no member to return.
        """
        from repl.repl import Repl
        repl = Repl()
        repl.cmd_theory('rat')
        repl.cmd_goal('rat_rel (Pair (1::int) (0::nat)) (Pair (0::int) (1::nat))')
        for line in ZERO_CLASS_STEPS:
            repl.run_line(line)
        self.assertFalse(repl.failed)
        self.assertEqual(repl.sps.num_gaps, 0)

    def testRealTheoryStillLoads(self):
        """`real` imports `rat`; the new representation must not break it."""
        basic.load_theory('real')
        from kernel import theory
        self.assertIsNotNone(theory.get_theorem('rat_linorder'))


if __name__ == '__main__':
    unittest.main()
