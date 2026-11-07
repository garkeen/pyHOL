# Tests for the option size family (library/option_size.pyhol).

"""`option_size` is the size family `datgen` would have generated with the
datatype, stated where arithmetic is in scope: `option` is declared under
`logic_base`/`wf_base`, so its family is left pending there.  The measure
engine reads `<ty>_size` from the theory, so this theory is what makes an
option argument measurable.
"""

import unittest

from kernel import theory
from kernel.type import TConst
from core import basic
from core import fungen
from core.verify import validate_theory, COMPUTATION_ORACLES

NatType = TConst('nat')

API = ['option_size_def', 'option_size_def_1', 'option_size_def_2',
       'option_size_exhaustive', 'option_size_cases', 'option_size_elims',
       'option_size_induct']


class OptionSizeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import method.stable_state  # noqa: F401  wires the replay pipeline
        basic.load_metadata()

    def testTheoryValidates(self):
        for fn in basic.get_import_order(['option_size']):
            basic.load_theory_cache(fn)
        statuses, errors = validate_theory('option_size', force=False,
                                           trust=COMPUTATION_ORACLES)
        self.assertEqual(set(statuses.values()), {'VALID'}, errors)

    def testFamilyIsThere(self):
        basic.load_theory('option_size')
        for name in API:
            self.assertIsNotNone(theory.get_theorem(name), name)

    def testTheMeasureSearchFindsIt(self):
        basic.load_theory('option_size')
        fam = fungen._size_family(TConst('option', NatType), set())
        self.assertIsNotNone(fam)
        sz, ptypes, (arity, table) = fam
        self.assertEqual(sz, 'option_size')
        self.assertEqual(ptypes, [NatType])
        self.assertEqual(arity, 1)
        self.assertIn('SomeC', table)
        self.assertEqual(table['SomeC'][0], 'option_size_def_2')

    def testConsumerImportSeesFamily(self):
        basic.load_theory('heap')
        self.assertIsNotNone(
            fungen._size_family(TConst('option', NatType), set()))


if __name__ == '__main__':
    unittest.main()
