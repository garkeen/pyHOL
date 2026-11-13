# Tests for the heap encoding instances (library/heap.pyhol).

"""Active: the heap theory replays VALID, the six `heap_encode` instance
laws are proved, and the Cantor-pairing lemmas they depend on are present
and VALID.
"""

import unittest

from kernel import theory
from core import basic
from core.verify import validate_theory, COMPUTATION_ORACLES


ENCODE_LAWS = [
    'heap_encode_nat',
    'heap_encode_bool',
    'heap_encode_unit',
    'heap_encode_option',
    'heap_encode_list',
    'heap_encode_prod',
]

PAIR_LEMMAS = [
    'pair_even_step',
    'pair_half_aux',
    'pair_half',
    'pair_two_cancel',
    'pair_two_lt_cancel',
    'pair_tri_succ',
    'pair_tri_lt',
    'pair_tri_le',
    'pair_encode_lt',
    'pair_encode_inj',
    'pair_decode_encode',
]


class HeapEncodeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import method.stable_state  # noqa: F401  wires the replay pipeline
        basic.load_metadata()

    def testTheoryValidates(self):
        for fn in basic.get_import_order(['heap']):
            basic.load_theory_cache(fn)
        statuses, errors = validate_theory('heap', force=True,
                                           trust=COMPUTATION_ORACLES)
        self.assertEqual([], [n for n, s in statuses.items()
                              if s == 'STEP_FAILED'], errors)
        for name in ENCODE_LAWS:
            self.assertEqual('VALID', statuses.get(name), (name, errors))
        for name in PAIR_LEMMAS:
            self.assertEqual('VALID', statuses.get(name), (name, errors))
        self.assertEqual(set(statuses.values()), {'VALID'}, errors)

    def testEncodeLawsAreTheorems(self):
        basic.load_theory('heap')
        for name in ENCODE_LAWS + PAIR_LEMMAS:
            self.assertIsNotNone(theory.get_theorem(name),
                                 'missing theorem %s' % name)


if __name__ == '__main__':
    unittest.main()
