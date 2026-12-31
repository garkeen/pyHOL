"""Unit test for pyhol export direction metadata and item text.

pyhol self-describes method directions (_BACKWARD_METHODS /
_FORWARD_METHODS) so that syntax does not import the method layer
(audit §9.5).  These tests lock the copy against drift from
method.stable_state, which owns the semantics.  The text level of a
`fun` block (its `and` continuations) is checked here too: it is the
parser's and the exporter's shared shape.
"""

import unittest


class PyholFunBlockTest(unittest.TestCase):
    """`fun ... and ...` parses into one item and exports back."""

    def testMutualBlockRoundTrip(self):
        from syntax import pyhol
        src = ("theory t\nimports\n\n"
               "fun even2 :: nat => bool\n"
               "  | even2 0 = true\n"
               "  | even2 (Suc n) = odd2 n\n"
               "and odd2 :: nat => bool\n"
               "  | odd2 0 = false\n"
               "  | odd2 (Suc n) = even2 n\n")
        item = pyhol.parse_pyhol(src)['content'][0]
        self.assertEqual(item['ty'], 'def.ind')
        self.assertEqual([g['name'] for g in item['groups']],
                         ['even2', 'odd2'])
        self.assertEqual([len(g['rules']) for g in item['groups']], [2, 2])

        text = pyhol.export_pyhol(pyhol.parse_pyhol(src))
        self.assertIn('fun even2 :: nat ⇒ bool', text)
        self.assertIn('and odd2 :: nat ⇒ bool', text)
        self.assertIn('| odd2 (Suc n) = even2 n', text)
        again = pyhol.parse_pyhol(text)['content'][0]
        self.assertEqual(again, item)

    def testSingleFunctionKeepsTheFlatShape(self):
        from syntax import pyhol
        src = ("theory t\nimports\n\n"
               "fun f :: nat => nat\n"
               "  measure n\n"
               "  | f 0 = 0\n"
               "  | f (Suc n) = f n\n")
        item = pyhol.parse_pyhol(src)['content'][0]
        self.assertNotIn('groups', item)
        self.assertEqual(item['name'], 'f')
        self.assertEqual(item['measure'], ['n'])
        text = pyhol.export_pyhol(pyhol.parse_pyhol(src))
        self.assertIn('fun f :: nat ⇒ nat', text)
        self.assertNotIn('and ', text)

    def testMutualBlockStopsAtTheNextItem(self):
        from syntax import pyhol
        src = ("theory t\nimports\n\n"
               "fun even2 :: nat => bool\n"
               "  | even2 0 = true\n"
               "and odd2 :: nat => bool\n"
               "  | odd2 (Suc n) = even2 n\n"
               "theorem th\n  prop true\n")
        d = pyhol.parse_pyhol(src)
        self.assertEqual(len(d['content']), 2)
        self.assertEqual(d['content'][1]['name'], 'th')


class PyholDatatypeFamilyTest(unittest.TestCase):
    """`datatype ... and ...` parses into one item and exports back.

    A family is a block of types the way a mutual `fun` is a block of
    functions: one item carrying `groups`, because the types are declared
    together and a constructor of one may hold another.
    """

    def testFamilyRoundTrip(self):
        from syntax import pyhol
        src = ("theory t\nimports\n\n"
               "datatype mtree =\n"
               "  | MLeaf :: mtree\n"
               "  | MNode (l :: mtree) (f :: mforest) :: mtree\n"
               "and mforest =\n"
               "  | MNil :: mforest\n"
               "  | MCons (t :: mtree) (f :: mforest) :: mforest\n")
        item = pyhol.parse_pyhol(src)['content'][0]
        self.assertEqual(item['ty'], 'type.ind')
        self.assertEqual([g['name'] for g in item['groups']],
                         ['mtree', 'mforest'])
        self.assertEqual([len(g['constrs']) for g in item['groups']], [2, 2])
        self.assertEqual(item['groups'][0]['constrs'][1],
                         {'name': 'MNode', 'args': ['l', 'f'],
                          'type': 'mtree ⇒ mforest ⇒ mtree'})

        text = pyhol.export_pyhol(pyhol.parse_pyhol(src))
        self.assertIn('datatype mtree =', text)
        self.assertIn('and mforest =', text)
        self.assertIn('| MCons (t :: mtree) (f :: mforest) :: mforest', text)
        again = pyhol.parse_pyhol(text)['content'][0]
        self.assertEqual(again, item)

    def testTwoDatatypesInARowAreNotAFamily(self):
        """Only `and` continues a block.

        Two declarations in a row are two types on their own (`string`
        declares `char` and then `string`): reading the second as a family
        would declare it together with the first, and take its
        constructors for the first's.
        """
        from syntax import pyhol
        src = ("theory t\nimports\n\n"
               "datatype char2 =\n"
               "  | Char2 (v :: nat) :: char2\n\n"
               "datatype string2 =\n"
               "  | String2 (s :: char2 list) :: string2\n")
        content = pyhol.parse_pyhol(src)['content']
        self.assertEqual([it['name'] for it in content],
                         ['char2', 'string2'])
        self.assertNotIn('groups', content[0])
        self.assertEqual([c['name'] for c in content[0]['constrs']],
                         ['Char2'])
        self.assertEqual([c['name'] for c in content[1]['constrs']],
                         ['String2'])

    def testASingleTypeKeepsTheFlatShape(self):
        from syntax import pyhol
        src = ("theory t\nimports\n\n"
               "datatype tri2 =\n"
               "  | T2 (a :: tri2) (b :: tri2) :: tri2\n")
        item = pyhol.parse_pyhol(src)['content'][0]
        self.assertNotIn('groups', item)
        self.assertEqual(item['name'], 'tri2')
        self.assertEqual(item['args'], [])
        self.assertEqual(len(item['constrs']), 1)


class PyholDirectionTest(unittest.TestCase):
    def testBackwardForwardInSyncWithStableState(self):
        from syntax import pyhol
        from method.stable_state import BACKWARD, FORWARD

        # The export table names the methods whose arrows are written out;
        # macro methods registered later inherit the default, so it is a
        # subset rather than an equality.
        self.assertLessEqual(pyhol._BACKWARD_METHODS, BACKWARD)
        self.assertLessEqual(pyhol._FORWARD_METHODS, FORWARD)

    def testPyholDoesNotImportServerOrFramework(self):
        """syntax/pyhol.py must not import method.* or core.*
        at any nesting level (audit §9.5: syntax only depends on
        kernel+util)."""
        import ast
        import io
        import os

        path = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            'pyhol.py')
        tree = ast.parse(io.open(path, encoding='utf-8').read())
        mods = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                mods.update(a.name for a in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                mods.add(node.module)
        bad = [m for m in mods
               if m == 'server' or m.startswith('method.')
               or m == 'framework' or m.startswith('core.')
               or m == 'domains' or m.startswith('theories.')]
        self.assertEqual(bad, [])


class PyholQuotientTest(unittest.TestCase):
    """`quotient ... domain=...` parses and exports back."""

    def testDomainRoundTrip(self):
        from syntax import pyhol
        src = ("theory t\nimports\n\n"
               "quotient myq (mk_myq, dest_myq) myrel domain=dom\n")
        item = pyhol.parse_pyhol(src)['content'][0]
        self.assertEqual(item['ty'], 'type.quot')
        self.assertEqual(item['rel'], 'myrel')
        self.assertEqual(item['domain'], 'dom')

        text = pyhol.export_pyhol(pyhol.parse_pyhol(src))
        self.assertIn(
            'quotient myq (mk_myq, dest_myq) myrel domain=dom', text)
        again = pyhol.parse_pyhol(text)['content'][0]
        self.assertEqual(again, item)

    def testNoDomainOmitsKey(self):
        from syntax import pyhol
        src = ("theory t\nimports\n\n"
               "quotient myq (mk_myq, dest_myq) myrel\n")
        item = pyhol.parse_pyhol(src)['content'][0]
        self.assertNotIn('domain', item)
        text = pyhol.export_pyhol(pyhol.parse_pyhol(src))
        self.assertNotIn('domain=', text)


class PyholStepEscapeTest(unittest.TestCase):
    """Multiline / escaped step arguments round-trip cleanly."""

    def testCutNewlineAndQuotesRoundTrip(self):
        from syntax import pyhol
        step = {
            'method_name': 'cut',
            'cut_goal': 'a = b\n& "c" = d',
            'goal': 2,
        }
        line = pyhol._export_step(step)
        self.assertEqual(line, 'cut "a = b\\n& \\"c\\" = d" goal=2')
        parsed = pyhol._parse_step_line(line)
        self.assertEqual(parsed['cut_goal'], step['cut_goal'])
        self.assertEqual(parsed['goal'], 2)

    def testForwardStepWithNoneGoalExportsNewFormat(self):
        from syntax import pyhol
        step = {
            'method_name': 'rewrite',
            'theorem': 'conj_comm',
            'goal': None,
            'facts': [1],
            'target': 'fact',
            'loc': '1.b',
            'new_ids': [5],
            'new_items': [{'sid': 5, 'prop': 'P x ∧ A'}],
        }
        line = pyhol._export_step(step)
        self.assertTrue(line.startswith('→ rewrite conj_comm '), line)
        self.assertNotIn('0:', line)
        self.assertNotIn('new_items', line)
        parsed = pyhol._parse_step_line(line)
        self.assertEqual(parsed['method_name'], 'rewrite')
        self.assertEqual(parsed['theorem'], 'conj_comm')
        self.assertEqual(parsed['target'], 'fact')
        self.assertEqual(parsed['loc'], '1.b')
        self.assertEqual(parsed['facts'], [1])

    def testExportStepRejectsLegacyGoalIdAndInvalidGoal(self):
        from syntax import pyhol
        with self.assertRaises(AssertionError):
            pyhol._export_step({'method_name': 'intro', 'goal_id': '0'})
        with self.assertRaises(AssertionError):
            pyhol._export_step({'method_name': 'intro', 'goal': '0'})
        with self.assertRaises(AssertionError):
            pyhol._export_step({'goal': 0})


if __name__ == "__main__":
    unittest.main()
