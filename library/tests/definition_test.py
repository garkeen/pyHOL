# Tests for the definition-first batch: the new definitions exist, and the
# old definitional axioms are now theorem statements without proofs.

import unittest
from pathlib import Path

from core import basic
from kernel import theory
from syntax.pyhol import parse_pyhol

LIBRARY = Path(__file__).resolve().parents[2] / 'library'
DEFINITION_TYPES = {'def', 'def.ind', 'def.pred', 'type.ind', 'type.abbrev',
                    'type.quot', 'class'}

# Remaining definition debt after D1, D2, and D3.
# Update this ledger when a batch lands.
EXPECTED_UNDEFINED = {
    'Some', '_VAR', 'undefined',
}

# The four TCB axioms: HOL foundation plus set extensionality.
EXPECTED_AXIOMS = {
    'classical', 'eta_conversion', 'some_ax', 'set_equal_iff',
}


def _item(theory_name, item_name):
    for item in basic.theory_cache[theory_name]['content']:
        if getattr(item, 'name', None) == item_name:
            return item
    return None


def _scan_library():
    consts = set()
    defined = set()
    axioms = set()
    for path in sorted(LIBRARY.glob('*.pyhol')):
        data = parse_pyhol(path.read_text(encoding='utf-8'))
        for item in data['content']:
            ty = item.get('ty')
            name = item.get('name')
            if ty == 'def.ax' and name:
                consts.add(name)
            elif ty in DEFINITION_TYPES and name:
                defined.add(name)
            elif ty == 'thm.ax' and name:
                axioms.add(name)
    return consts - defined, axioms


class DefinitionFirstTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        basic.load_metadata()

    def testItsetDefined(self):
        basic.load_theory('iterate')
        self.assertIsNotNone(theory.get_theorem('itset_def'))
        self.assertIsNone(_item('iterate', 'finite_recursion').steps)

    def testNatDivisionDefined(self):
        basic.load_theory('nat')
        self.assertIsNotNone(theory.get_theorem('nat_divide_def'))
        self.assertIsNotNone(theory.get_theorem('nat_modulus_def'))
        self.assertIsNone(_item('nat', 'division_0').steps)

    def testSetCardinalityDefined(self):
        basic.load_theory('set')
        self.assertIsNotNone(theory.get_theorem('card_def'))
        self.assertIsNotNone(theory.get_theorem('countable_def'))
        self.assertIsNone(_item('set', 'card_empty').steps)
        self.assertIsNone(_item('set', 'card_insert').steps)

    def testRealInverseDefined(self):
        basic.load_theory('real')
        self.assertIsNotNone(theory.get_theorem('real_inverse_def'))

    def testUminusDefined(self):
        basic.load_theory('int')
        self.assertIsNotNone(theory.get_theorem('uminus_def'))

    def testLogicConstantsDefined(self):
        basic.load_theory('logic_base')
        for name in ('true_def', 'false_def', 'conj_def', 'disj_def',
                     'neg_def', 'exists_def', 'The_def', 'IF_def'):
            self.assertIsNotNone(theory.get_theorem(name), name)

    def testLogicRulesDerived(self):
        basic.load_theory('logic_base')
        for name in ('true_i', 'neg_i', 'neg_e', 'disj_i1', 'disj_i2',
                     'false_e', 'conj_i', 'conj_d1', 'conj_d2', 'disj_e',
                     'ex_i', 'ex_e', 'the_equality', 'if_p', 'if_not_p',
                     'extension'):
            item = _item('logic_base', name)
            self.assertIsNotNone(item, name)
            self.assertEqual(item.ty, 'thm', name)
            self.assertTrue(item.steps, name)
            self.assertIsNotNone(theory.get_theorem(name), name)

    def testNetAndTopologyDefined(self):
        basic.load_theory('metric')
        for name in ('netfilter_def', 'netlimits_def', 'within_def',
                     'eventually_def', 'sequentially_def', 'netlimit_def',
                     'at_infinity_def', 'real_compact_def'):
            self.assertIsNotNone(theory.get_theorem(name), name)
        basic.load_theory('topology')
        self.assertIsNotNone(theory.get_theorem('open_in_def'))

    def testAnalysisPredicatesDefined(self):
        basic.load_theory('integral')
        for name in ('at_def', 'continuous_def', 'continuous_on_def',
                     'has_v_derivative_def'):
            self.assertIsNotNone(theory.get_theorem(name), name)

    def testSeriesAndRealIntegralDefined(self):
        basic.load_theory('transcendentals')
        self.assertIsNotNone(theory.get_theorem('infsum_def'))
        basic.load_theory('realintegral')
        self.assertIsNotNone(theory.get_theorem('has_real_integral_def'))

    def testIntegralAndOfIntDefined(self):
        basic.load_theory('integral')
        for name in ('tagged_partition_def', 'tagged_fine_def',
                     'riemann_sum_def', 'has_integral_compact_interval_def',
                     'has_integral_def'):
            self.assertIsNotNone(theory.get_theorem(name), name)
        basic.load_theory('real')
        self.assertIsNotNone(theory.get_theorem('of_int_def'))

    def testIntAndRatConstructed(self):
        basic.load_theory('int')
        for name in ('int_rel_def', 'int_abs_rep', 'int_rep_abs',
                     'int_class_def', 'int_rep_def', 'int_of_nat_def',
                     'int_plus_def', 'int_times_def', 'int_less_eq_def',
                     'int_less_def', 'int_minus_def',
                     'int_nat_power_def_1', 'int_nat_power_def_2'):
            self.assertIsNotNone(theory.get_theorem(name), name)
        basic.load_theory('rat')
        for name in ('rat_rel_def', 'rat_abs_rep', 'rat_rep_abs',
                     'rat_class_def', 'rat_rep_def', 'rat_of_nat_def',
                     'rat_plus_def', 'rat_minus_def', 'rat_times_def',
                     'rat_zero_def', 'rat_one_def', 'rat_less_eq_def',
                     'rat_less_def', 'rat_nat_power_def_1',
                     'rat_nat_power_def_2'):
            self.assertIsNotNone(theory.get_theorem(name), name)

    def testRealConstructed(self):
        basic.load_theory('real')
        for name in ('real_rel_def', 'real_abs_rep', 'real_rep_abs',
                     'real_class_def', 'real_rep_def', 'real_of_nat_def',
                     'real_plus_def', 'real_times_def', 'real_less_eq_def'):
            self.assertIsNotNone(theory.get_theorem(name), name)

    def testUndefinedConstantLedger(self):
        undefined, _ = _scan_library()
        self.assertEqual(undefined, EXPECTED_UNDEFINED)

    def testAxiomLedger(self):
        _, axioms = _scan_library()
        self.assertEqual(axioms, EXPECTED_AXIOMS)
