"""Static structure lint for the prod/record split.

`prod` is canonical: it owns the product datatype, `Pair`, the
projections and extensionality.  `record` is a compatibility layer whose
type is only an abbreviation for `prod`; it must not declare a datatype
of its own or depend on `list`.
"""

import unittest
from pathlib import Path


LIB = Path(__file__).resolve().parents[1]


class StructureTest(unittest.TestCase):
    def testRecordIsTypeAbbreviationOverProd(self):
        text = (LIB / 'record.pyhol').read_text(encoding='utf-8')
        self.assertIn('typeabbrev record', text)
        self.assertNotIn('datatype record', text)

    def testProdHasPairExt(self):
        text = (LIB / 'prod.pyhol').read_text(encoding='utf-8')
        self.assertIn('theorem pair_ext', text)

    def testRecordDoesNotImportList(self):
        text = (LIB / 'record.pyhol').read_text(encoding='utf-8')
        imported = []
        for line in text.splitlines():
            if line.startswith('imports '):
                imported.extend(name.strip()
                                for name in line[len('imports '):].split(','))
        self.assertNotIn('list', imported)


if __name__ == '__main__':
    unittest.main()
