"""Static naming lint for the .pyhol library.

Declarations use snake_case.  Datatype constructors are HOL-style
capitalized names and are not checked.  The exemptions are constants that
are fixed by the kernel or by the imported libraries.

The ``_impl`` suffix marks imperative ``heap_monad`` declarations, so a
monadic ``def``/``fun`` never carries the ``_imp`` suffix, and a theorem
never carries ``_impl``: theorem names state the logic, not the
implementation that realises it.

The ``_fun`` suffix marks pure function models, so a ``def``/``fun`` with
that suffix never returns ``heap_monad``.  Compound words such as
``to_fun``/``_to_fun`` and ``comp_fun``/``_comp_fun`` are not
function-model suffixes.

The ``_assn`` suffix marks the separation-logic assertion layer, so an
``_assn`` ``def``/``fun`` returns ``assn`` (or an assertion-layer
predicate; ``in_range_assn`` is the documented bool-valued exception).
"""

import re
import unittest
from pathlib import Path


LIB = Path(__file__).resolve().parents[1]
DECL = re.compile(
    r'^(def|fun|theorem|axiom|inductive|typeabbrev|datatype|quotient|class|const)'
    r"\s+([A-Za-z_][\w']*)([^\n]*)", re.M)
RULE = re.compile(r"^\s*\|\s*([A-Za-z_][\w']*)\s*:", re.M)
SNAKE = re.compile(r'^[a-z][a-z0-9_]*$')
# Display-only mirrors of EmptyTheory() builtins live in logic_base.pyhol
# with a leading '_' to avoid colliding with the real symbols.
EXEMPT = {
    'The', 'IF', 'Let', 'Some', '_VAR', 'undefined', 'Pre', 'Sigma', 'S',
    '_bool', '_fun', '_equals', '_implies', '_all',
}
ASSN_EXEMPT = {'in_range_assn'}


def declarations(text):
    for m in DECL.finditer(text):
        yield m.group(1), m.group(2), m.group(3)


def declaration_names(text):
    for kind, name, _ in declarations(text):
        yield kind, name


def declared_type(tail):
    """Type text of a declaration line, without the defining body."""
    if '::' not in tail:
        return ''
    ty = tail.split('::', 1)[1]
    body = ty.find(' =')
    return ty if body == -1 else ty[:body]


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

    def testMonadicDeclarationsAreNotImpSuffixed(self):
        bad = []
        for path in sorted(LIB.glob('*.pyhol')):
            text = path.read_text(encoding='utf-8')
            for kind, name, tail in declarations(text):
                if kind not in ('def', 'fun') or not name.endswith('_imp'):
                    continue
                if 'heap_monad' in declared_type(tail):
                    bad.append('%s: %s %s' % (path.name, kind, name))
        self.assertEqual([], bad)

    def testFunSuffixedDeclarationsArePure(self):
        bad = []
        for path in sorted(LIB.glob('*.pyhol')):
            text = path.read_text(encoding='utf-8')
            for kind, name, tail in declarations(text):
                if kind not in ('def', 'fun') or not name.endswith('_fun'):
                    continue
                if name in ('to_fun', 'comp_fun'):
                    continue
                if name.endswith(('_to_fun', '_comp_fun')):
                    continue
                if 'heap_monad' in declared_type(tail):
                    bad.append('%s: %s %s' % (path.name, kind, name))
        self.assertEqual([], bad)

    def testAssnSuffixedDeclarationsAreAssertions(self):
        bad = []
        for path in sorted(LIB.glob('*.pyhol')):
            text = path.read_text(encoding='utf-8')
            for kind, name, tail in declarations(text):
                if kind not in ('def', 'fun') or not name.endswith('_assn'):
                    continue
                if name in ASSN_EXEMPT:
                    continue
                if 'assn' not in declared_type(tail):
                    bad.append('%s: %s %s' % (path.name, kind, name))
        self.assertEqual([], bad)

    def testTheoremsAreNotImplSuffixed(self):
        bad = []
        for path in sorted(LIB.glob('*.pyhol')):
            text = path.read_text(encoding='utf-8')
            for kind, name, _ in declarations(text):
                if kind == 'theorem' and name.endswith('_impl'):
                    bad.append('%s: theorem %s' % (path.name, name))
        self.assertEqual([], bad)


if __name__ == '__main__':
    unittest.main()
