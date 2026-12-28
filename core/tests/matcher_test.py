# Author: Bohua Zhan

import unittest

from kernel.type import TVar, Type, TyInst
from kernel import theory
from syntax.numeral import NatType
from kernel.term import Var, Const, Abs, Term, Inst
from core import basic
from core import matcher
from core.matcher import first_order_match, MatchException
from syntax import parser
from core import context


class MatcherTest(unittest.TestCase):
    def testHigherOrderContextMatch(self):
        basic.load_theory('nat')
        th = theory.get_theorem('if_abs_cong_dep')
        eq = th.prop.strip_comb()[1][1]
        target = parser.parse_term(
            "(%v::nat. (if v = v then v else 0) + v) = (%v::nat. v + v)")
        inst = first_order_match(eq, target)
        self.assertIn('C', inst)
        self.assertIn('A', inst)

    def testInputInstNotMutated(self):
        """The public matcher still copies the caller's instantiation."""
        context.set_context('nat', vars={'a': 'nat', 'b': 'nat'})
        pat = context.parse_term('?x = a')
        t = context.parse_term('b = a')
        inst = Inst()
        res = first_order_match(pat, t, inst)
        self.assertEqual(res['x'], t.args[0])
        self.assertFalse(inst)

        pats = [context.parse_term('?x = a'), context.parse_term('?y = b')]
        ts = [context.parse_term('b = a'), context.parse_term('a = b')]
        res = matcher.first_order_match_list(pats, ts, inst)
        self.assertTrue(res)
        self.assertFalse(inst)

    def testIsPattern(self):
        test_data = [
            ("?a", True),
            ("?f ?a", False),
            ("?m + ?n", True),
            ("%x. ?P x", True),
            ("?P (THE x. ?P x)", False),
            ("(!x. ?P x) & ?P x", True),
            ("?P x & (!x. ?P x)", True),
            ("?P ?x & ?x > 0", True),
            ("?P (?x + 1)", False),
            ("∀x. ∀s. ?Q s ⟶ ¬x ∈ s ⟶ finite s ⟶ ?Q (insert x s)", True),
        ]

        context.set_context('set', svars={
            "f": "'a => 'b", "a": "'a", "m": "nat", "n": "nat",
            "P": "nat => bool", "Q": "nat set => bool", "x": "nat", "s": "nat set"})
        for t, res in test_data:
            t = context.parse_term(t)
            self.assertEqual(matcher.is_pattern(t, []), res)

    def run_test(self, thy_name, pat, t, *, vars=None, svars=None, tyinst=None, inst=None, failed=None):
        context.set_context(thy_name, vars=vars, svars=svars)

        pat, t = Term(pat), Term(t)
        inst = Inst((nm, Term(s)) for nm, s in inst.items()) if inst is not None else Inst()
        if tyinst is not None:
            inst.tyinst = TyInst((nm, Type(s)) for nm, s in tyinst.items())

        if failed is not None:
            self.assertRaises(failed, first_order_match, pat, t)
            return

        self.assertEqual(first_order_match(pat, t), inst)

    def testEqualityPatternOnlyMatchesEquality(self):
        """An equality pattern must not match a differently-headed predicate.

        The matcher's equality case compares the two sides directly (so a
        higher-order function variable in the left side is instantiated
        before the right side); it must still require the target to be an
        equality, otherwise `?x = ?y` would match `a <= b` and search would
        suggest `iff_i` for a conjunction goal.
        """
        svars = {'x': 'nat', 'y': 'nat'}
        vars = {'a': 'nat', 'b': 'nat'}
        self.run_test('nat', '?x = ?y', 'a <= b', vars=vars, svars=svars,
                      failed=MatchException)
        self.run_test('nat', '?x = ?y', 'a = b', vars=vars, svars=svars,
                      inst={'x': 'a', 'y': 'b'})

    def testFirstOrderMatchBasic(self):
        """Basic tests."""
        test_data = [
            ("?x", "a", {"x": "a"}),
            ("?x", "(0::nat)", {"x": "(0::nat)"}),
            ("(0::nat)", "(0::nat)", {}),
            ("?x + ?y", "a + b", {"x": "a", "y": "b"}),
            ("?x + ?x", "a + a", {"x": "a"}),
            ("?x + ?x", "a + b", None),
        ]

        svars = {'x': "nat", 'y': "nat"}
        vars = {"a": "nat", "b": "nat"}
        for pat, t, inst in test_data:
            if inst is not None:
                self.run_test('nat', pat, t, vars=vars, svars=svars, inst=inst)
            else:
                self.run_test('nat', pat, t, vars=vars, svars=svars, failed=MatchException)

    def testFirstOrderMatchAbs(self):
        """Tests involving abstraction."""
        test_data = [
            ("%x::nat. ?y", "%x::nat. a", {"y": "a"}),
            ("%x::nat. (0::nat)", "%x::nat. (0::nat)", {}),
            ("%x::nat. ?y", "%x::nat. x", None),
            ("%x::nat. x", "%x::nat. x", {}),
            ("%x::nat. x", "%x::nat. a", None),
            ("%x::nat. ?y", "%x::nat. a + b", {"y": "a + b"}),
            ("%x::nat. ?y", "%x::nat. even x", None),
            ("%x::nat. %y::nat. x", "%x::nat. %y::nat. x", {}),
            ("%x::nat. %y::nat. x", "%x::nat. %y::nat. y", None),
        ]

        svars = {'y': 'nat'}
        vars = {"a": "nat", "b": "nat"}
        for pat, t, inst in test_data:
            if inst is not None:
                self.run_test('nat', pat, t, vars=vars, svars=svars, inst=inst)
            else:
                self.run_test('nat', pat, t, vars=vars, svars=svars, failed=MatchException)

    def testFirstOrderMatchFun(self):
        """Tests involving variables in function position."""
        test_data = [
            ("%x. ?P x", "%x. P x & Q x", {"P": "%x. P x & Q x"}),
            ("%x. ?P x & ?Q x", "%x. Q x & P x", {"P": "Q", "Q": "P"}),
            ("%x. ?P x & ?Q x", "%x. (P x & Q x) & R x", {"P": "%x. P x & Q x", "Q": "R"}),
            ("?x. ?P x", "?x. P x & Q x", {"P": "%x. P x & Q x"}),
            ("%x. ?P x", "P", {"P": "P"}),
            ("%x. ?P x", "if b then P else Q", {"P": "if b then P else Q"}),
        ]

        svars = {"P": "nat => bool", "Q": "nat => bool"}
        vars = {"P": "nat => bool", "Q": "nat => bool", "R": "nat => bool"}
        for pat, t, inst in test_data:
            self.run_test('nat', pat, t, vars=vars, svars=svars, inst=inst)

    def testFirstOrderMatchFun2(self):
        """More complex matching with variables in function position."""
        test_data = [
            ("?f ?x + ?g ?y + ?x + ?y", "p a + q b + a + b", {"f": "p", "g": "q", "x": "a", "y": "b"}),
            ("?f ?x + ?x", "p (a + b) + (a + b)", {"f": "p", "x": "a + b"}),
            ("?f ?x + ?x", "(p a + q a) + a", {"f": "%x. p x + q x", "x": "a"}),
            ("?f ?x + ?x", "p (q a) + a", {"f": "%x. p (q x)", "x": "a"}),
        ]

        svars = {"f": "nat => nat", "g": "nat => nat", "x": "nat", "y": "nat"}
        vars = {"p": "nat => nat", "q": "nat => nat", "a": "nat", "b": "nat"}
        for pat, t, inst in test_data:
            self.run_test('nat', pat, t, vars=vars, svars=svars, inst=inst)

    def testFirstOrderMatchFun3(self):
        """Heuristic matching for variables in function position."""
        test_data = [
            ("%x. ?f (?m x + ?c)", "%x. g (r x + 0)", {"f": "g", "m": "r", "c": "(0::nat)"}),
            ("%x. ?f (?m x)", "%x. g (r x)", {"f": "g", "m": "r"}),
        ]

        svars = {"f": "nat => nat", "m": "nat => nat", "c": "nat"}
        vars = {"g": "nat => nat", "r": "nat => nat"}
        for pat, t, inst in test_data:
            self.run_test('nat', pat, t, vars=vars, svars=svars, inst=inst)

    def testFirstOrderMatchFun4(self):
        """Heuristic matching with type instantiations."""
        test_data = [
            ("%x. ?f (?g x)", "%y. g (f y)", {'a': 'nat', 'b': 'nat', 'c': 'nat'}, {"f": "g", "g": "f"}),
        ]

        svars = {'f': "?'b => ?'c", 'g': "?'a => ?'b"}
        vars = {'g': 'nat => nat', 'f': 'nat => nat'}
        for pat, t, tyinst, inst in test_data:
            self.run_test('nat', pat, t, vars=vars, svars=svars, tyinst=tyinst, inst=inst)

    def testFirstOrderMatchFun5(self):
        """No reduction when function is an operator."""
        test_data = [
            ("%x. ?f x - ?g x", "%x. f x - (f b - f a) / (b - a) * x", {"f": "f", "g": "%x. (f b - f a) / (b - a) * x"}),
            ("%x. ?f x", "%x. comp_fun g f x", {"f": "comp_fun g f"}),
            ("%x. ?f x", "%x. if a >= b then a else x", {"f": "%x. if a >= b then a else x"})
        ]

        svars = {'f': 'real => real', 'g': 'real => real'}
        vars = {'f': 'real => real', 'g': 'real => real', 'a': 'real', 'b': 'real'}
        for pat, t, inst in test_data:
            self.run_test('real', pat, t, vars=vars, svars=svars, inst=inst)

    def testFirstOrderMatchType(self):
        """Tests involving type variables."""
        test_data = [
            ("?x", "m", {"a": "nat"}, {"x": "m"}),
        ]

        svars = {"x": "?'a"}
        vars = {"m": "nat"}
        for pat, t, tyinst, inst in test_data:
            self.run_test('nat', pat, t, vars=vars, svars=svars, tyinst=tyinst, inst=inst)

    def testMultiArgHeuristicHeadMatch(self):
        """A curried binary operator SVar head matches multi-arg applications."""
        svars = {'op': "?'a => ?'a => ?'a", 'f': "?'b => ?'a", 'x': "?'b", 'y': "?'a"}
        vars = {'g': "nat => nat", 'a': "nat", 'b': "nat"}
        self.run_test(
            'nat', '?op (?f ?x) ?y', 'g a + b',
            vars=vars, svars=svars,
            tyinst={'a': 'nat', 'b': 'nat'},
            inst={'op': '(plus::nat => nat => nat)', 'f': 'g', 'x': 'a', 'y': 'b'})


if __name__ == "__main__":
    unittest.main()
