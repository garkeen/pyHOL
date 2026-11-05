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

# Remaining definition debt after D1. Update this ledger when a batch lands.
EXPECTED_UNDEFINED = {
    'IF', 'Some', 'The', '_VAR', 'conj', 'disj', 'exists', 'false', 'neg',
    'true', 'undefined',
    'at', 'at_infinity', 'atreal', 'continuous', 'continuous_on', 'eventually',
    'has_integral', 'has_real_integral', 'has_v_derivative', 'infsum',
    'netlimit', 'of_int', 'open_in', 'real_compact', 'sequentially',
    'uminus', 'within',
}


def _item(theory_name, item_name):
    for item in basic.theory_cache[theory_name]['content']:
        if getattr(item, 'name', None) == item_name:
            return item
    return None


def _scan_library():
    consts = set()
    defined = set()
    axioms = 0
    for path in sorted(LIBRARY.glob('*.pyhol')):
        data = parse_pyhol(path.read_text(encoding='utf-8'))
        for item in data['content']:
            ty = item.get('ty')
            name = item.get('name')
            if ty == 'def.ax' and name:
                consts.add(name)
            elif ty in DEFINITION_TYPES and name:
                defined.add(name)
            elif ty == 'thm.ax':
                axioms += 1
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

    def testUndefinedConstantLedger(self):
        undefined, _ = _scan_library()
        self.assertEqual(undefined, EXPECTED_UNDEFINED)

    def testAxiomLedger(self):
        _, axioms = _scan_library()
        self.assertEqual(axioms, 23)
