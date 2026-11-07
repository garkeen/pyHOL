"""`size_expected` separates a missing family from a family that is not useful.

A datatype with no recursive or type-variable constructor argument gets no
size family: every equation would be the constant 1.  An early "Unknown
type" retry for such a datatype must not be reported as a size error.
"""

import unittest

from core import basic


class SizeExpectedTest(unittest.TestCase):
    def test_non_expected_size_is_not_an_error(self):
        basic.load_theory('gcl')
        cache = basic.theory_cache['gcl']
        self.assertIn('scalar_value', cache.get('size_pending') or [])
        self.assertNotIn('scalar_value', cache.get('size_errors') or {})

    def test_option_still_expects_its_family(self):
        basic.load_theory('option')
        cache = basic.theory_cache['option']
        self.assertEqual(cache.get('size_expected_pending'), ['option'])
        self.assertEqual(cache.get('size_errors'), {})
