# Tests for the library-validator CLI's subset selector.

import unittest

import validate_library


class ValidateLibraryCliTest(unittest.TestCase):
    def testOnlySeparateArgument(self):
        self.assertEqual(
            validate_library._parse_only(['x', '--only', 'a,b']),
            ['a', 'b'])

    def testOnlyEqualsArgument(self):
        self.assertEqual(
            validate_library._parse_only(['--only=rat,logic']),
            ['rat', 'logic'])

    def testOnlyLastArgumentIsIgnored(self):
        self.assertIsNone(validate_library._parse_only(['x', '--only']))

    def testNoOnly(self):
        self.assertIsNone(validate_library._parse_only(['--force']))

    def testEmptySelectionIsRejected(self):
        self.assertEqual(validate_library._parse_only(['--only=']), [])
