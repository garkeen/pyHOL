"""Static naming lint for the .pyhol library.

Declarations use snake_case.  Datatype constructors are HOL-style
capitalized names and are not checked.  The exemptions are constants that
are fixed by the kernel or by the imported libraries.
"""

import re
import unittest
from pathlib import Path


LIB = Path(__file__).resolve().parents[1]
DECL = re.compile(
    r'^(def|fun|theorem|axiom|inductive|typeabbrev|datatype|quotient|class|const)'
    r"\s+([A-Za-z_][\w']*)", re.M)
RULE = re.compile(r"^\s*\|\s*([A-Za-z_][\w']*)\s*:", re.M)
SNAKE = re.compile(r'^[a-z][a-z0-9_]*$')
EXEMPT = {'The', 'IF', 'Let', 'Some', '_VAR', 'undefined', 'Pre', 'Sigma', 'S'}


def declaration_names(text):
    for m in DECL.finditer(text):
        yield m.group(1), m.group(2)


def inductive_rule_names(text):
    lines = text.splitlines()
    inside = False
    for line in lines:
        if line.startswith('inductive '):
            inside = True
            continue
        if not inside:
            continue
        m = RULE.match(line)
        if m:
            yield m.group(1)
            continue
        if line.strip() == '' or line.lstrip().startswith('--'):
            continue
        if not line.startswith((' ', '\t')):
            inside = False


class NamingTest(unittest.TestCase):
    def testDeclarationsAreSnakeCase(self):
        bad = []
        for path in sorted(LIB.glob('*.pyhol')):
            text = path.read_text(encoding='utf-8')
            for kind, name in declaration_names(text):
                if name in EXEMPT or SNAKE.match(name):
                    continue
                bad.append('%s: %s %s' % (path.name, kind, name))
            for name in inductive_rule_names(text):
                if name not in EXEMPT and not SNAKE.match(name):
                    bad.append('%s: rule %s' % (path.name, name))
        self.assertEqual([], bad)


if __name__ == '__main__':
    unittest.main()
