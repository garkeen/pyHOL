"""Regression tests for the explicit AssertionError guards in search paths.

The tactics and macros below are tried as candidates by the method-layer
search handlers, which catch AssertionError to mean "this candidate does
not apply".  The audit converted those guards from ``assert`` to explicit
``raise AssertionError`` so they still reject candidates under ``python -O``.
"""

import unittest

from kernel.type import BoolType
from kernel.term import Abs, Var
from kernel.thm import Thm
from kernel.proofterm import ProofTerm
from syntax.numeral import Nat, NatType
from core import context
from core.macro.registry import apply_theorem_macro
from tactic import steps as tactic
from theories.expr.macro import avalI_eval
from theories.expr.util_expr import V


class StepsAssertOptTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        context.set_context('logic_base', vars={'a': "'a", 'b': "'a"})
        cls.A = Var('A', BoolType)
        cls.B = Var('B', BoolType)
        cls.C = Var('C', BoolType)

    def _sorry(self, prop):
        return ProofTerm.sorry(Thm(prop))

    def _assert_guard(self, fn, fragment):
        with self.assertRaises(AssertionError) as cm:
            fn()
        self.assertIn(fragment, str(cm.exception))

    def test_rule_rejects_extra_prevs(self):
        goal = self._sorry(context.parse_term('A & B'))
        self._assert_guard(
            lambda: tactic.rule().get_proof_term(
                args='conj_i',
                prevs=[goal, self._sorry(self.A), self._sorry(self.B),
                       self._sorry(self.C)]),
            '_backward_rule: too many previous facts')

    def test_rewrite_goal_rejects_no_effect(self):
        goal = self._sorry(
            context.parse_term('(if a = a then b else a) = b'))
        self._assert_guard(
            lambda: tactic.rewrite_goal().get_proof_term(
                args='if_p', prevs=[goal]),
            'rewrite: unable to apply theorem.')

    def test_apply_prev_rejects_extra_prevs(self):
        self._assert_guard(
            lambda: tactic.apply_prev().get_proof_term(
                prevs=[self._sorry(self.A), self._sorry(self.A),
                       self._sorry(self.B)]),
            'apply_prev: too many prev_pts')

    def test_accept_rejects_non_string_name(self):
        self._assert_guard(
            lambda: tactic.accept().get_proof_term(
                args=123, prevs=[self._sorry(self.A)]),
            'accept: theorem name must be a string')

    def test_apply_theorem_macro_rejects_extra_prevs(self):
        self._assert_guard(
            lambda: apply_theorem_macro().get_proof_term(
                'conj_i', [self._sorry(self.A), self._sorry(self.B),
                           self._sorry(self.C)]),
            'apply_theorem: too many prevs.')

    def test_apply_theorem_macro_rejects_unmatched_tyvar(self):
        self._assert_guard(
            lambda: apply_theorem_macro().get_proof_term('eq_refl', []),
            'apply_theorem: unmatched type variable')

    def test_avalI_eval_rejects_non_number(self):
        # A state that maps the variable to a non-number cannot yield an
        # avalI result; the macro helper must reject it as not applicable.
        state = Abs('x', NatType, self.B)
        self._assert_guard(
            lambda: avalI_eval(state, V(Nat(0))), 'get_avalI')


if __name__ == '__main__':
    unittest.main()
