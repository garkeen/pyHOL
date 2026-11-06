# Tests for the set theory (library/set.pyhol).

"""Subset/finite-set/cardinality closure lemmas.

Active: the subset and finite-set lemmas replay VALID. `card` and `countable`
are now definitions; the two card recursion equations are theorem statements
without proofs in the definition-first phase, so the card layer is pinned to
DEP_FAILED until those proofs land.
Passive: `insert a (delete A a) = A` needs its hypothesis, `finite A` cannot
be had from the insert lemma alone, `card_insert` needs the non-membership
hypothesis, `insert x A Sub B` needs the subset hypothesis, and the set instance
of `minus` (which makes `A - B` set difference) does not fire at a bare type
variable.
"""

import unittest

from kernel import theory
from core import basic
from core.verify import validate_theory, COMPUTATION_ORACLES


# Lemmas proved by this batch.  They are the foundation of the finite-set
# block: `finite_induct`/`finite_insert_imp`/`insert_delete` are what gets
# facts back out of the `finite_def` encoding.
NEW_LEMMAS = ['subset_e', 'subset_refl', 'subset_trans', 'subset_diff',
              'subset_insert', 'subset_insert_imp', 'delete_subset_insert',
              'subset_insert_delete', 'subset_inter_left', 'subset_inter_right',
              'subset_delete', 'inter_comm', 'union_comm', 'union_insert',
              'insert_delete',
              'finite_induct', 'finite_insert_imp', 'finite_fin_sub',
              'finite_subset', 'finite_insert', 'finite_union_imp',
              'finite_inter', 'finite_image', 'finite_delete', 'finite_diff',
              'image_insert',
              'image_combine', 'insert_absorb',
              'less_than_eq_empty', 'less_than_eq_insert', 'less_than_finite',
              'lfp_lowerbound', 'lfp_greatest', 'lfp_fix_upper', 'lfp_fix_lower']

# The cardinality layer: element-level helpers whose extra hypotheses are
# *not* redundant (see the passive tests below). The card-dependent lemmas
# are split out into CARD_LEMMAS_PENDING.
CARD_LEMMAS = ['insert_subset_imp', 'not_mem_delete_self',
               'delete_subset_insert_imp']

# Card-dependent lemmas. They use `card_empty`/`card_insert`, which are
# theorem statements without proofs until the definition-first phase ends.
CARD_LEMMAS_PENDING = ['less_than_card', 'card_image_inj', 'card_mono',
                       'card_image_le', 'card_subset_eq',
                       'card_le_bound_empty',
                       'surjective_imp_injective',
                       'surjective_iff_injective']

# Set algebra used when porting list facts (`set (xs @ ys)`, and the
# `strict_sorted`/`ordered_insert` proofs): union/insert manipulation, singleton
# membership, insert idempotence, plus the bounded-universal elimination that
# turns `∀z. z ∈ B ⟶ P z` into `P y` in one step.
LIST_SUPPORT_LEMMAS = ['empty_union', 'insert_union', 'insert_comm',
                       'subset_union_left', 'subset_union_right',
                       'all_mem_elim', 'mem_insert_self', 'insert_idem']

# What is left over after the cardinality layer. `set_equal_iff` is still a
# deliberate axiom; `card_empty`/`card_insert` are the recursion equations
# waiting to be proved from the new definition. Pinned so that anything
# slipping back to a non-VALID state fails this test loudly.
EXPECTED_NON_GREEN = {
    'set_equal_iff': 'AXIOM',
    'card_empty': 'UNPROVED',
    'card_insert': 'UNPROVED',
    'less_than_card': 'DEP_FAILED',
    'card_image_inj': 'DEP_FAILED',
    'card_le_bound_empty': 'DEP_FAILED',
    'card_mono': 'DEP_FAILED',
    'card_image_le': 'DEP_FAILED',
    'card_subset_eq': 'DEP_FAILED',
    'surjective_imp_injective': 'DEP_FAILED',
    'surjective_iff_injective': 'DEP_FAILED',
}


class SetTheoryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import method.stable_state  # noqa: F401  wires the replay pipeline
        basic.load_metadata()

    def testNewLemmasValid(self):
        """Every lemma of this batch is VALID after full replay."""
        for fn in basic.get_import_order(['set']):
            basic.load_theory_cache(fn)
        statuses, errors = validate_theory('set', force=False,
                                           trust=COMPUTATION_ORACLES)
        for name in NEW_LEMMAS + CARD_LEMMAS + LIST_SUPPORT_LEMMAS:
            self.assertEqual(statuses.get(name), 'VALID', errors)
        for name in CARD_LEMMAS_PENDING:
            self.assertEqual(statuses.get(name), 'DEP_FAILED', errors)
        self.assertEqual({k: v for k, v in statuses.items() if v != 'VALID'},
                         EXPECTED_NON_GREEN, errors)

    def testApiPresent(self):
        basic.load_theory('set')
        for name in NEW_LEMMAS + CARD_LEMMAS + LIST_SUPPORT_LEMMAS:
            self.assertIsNotNone(theory.get_theorem(name))

    def testSetDifferenceHasMinusInstance(self):
        """`A - B` is the overloaded arithmetic operator `minus`, and set.pyhol
        gives it a set instance, so a statement can be transcribed from auto2
        literally (`set ys - {x}`).  The instance is the definition theorem
        `fun_minus_def` (named after the type constructor, which is `fun`
        because `set` is a typeabbrev for `'a ⇒ bool`)."""
        from repl.repl import Repl
        basic.load_theory('set')
        self.assertIsNotNone(theory.get_theorem('fun_minus_def'))
        repl = Repl()
        repl.cmd_theory('set')
        repl.cmd_var("A 'a set")
        repl.cmd_var("B 'a set")
        repl.cmd_goal('A - B = diff A B')
        repl.run_line('← rewrite fun_minus_def goal=0')
        self.assertFalse(repl.failed)
        self.assertEqual(repl.sps.num_gaps, 0)

    def testSetDifferenceInstanceIsTypeSpecific(self):
        """The instance is an equation about `minus` at `'a set`; at a bare
        type variable there is no instance, so the same rewrite cannot fire."""
        from repl.repl import Repl
        repl = Repl()
        repl.cmd_theory('set')
        repl.cmd_var("A 'a")
        repl.cmd_var("B 'a")
        repl.cmd_goal('A - B = A - B')
        gaps_before = repl.sps.num_gaps
        repl.run_line('← rewrite fun_minus_def goal=0')
        self.assertTrue(repl.failed)
        self.assertEqual(repl.sps.num_gaps, gaps_before)

    def testInsertDeleteNeedsHypothesis(self):
        """`insert a (delete A a) = A` is not definitionally true: without
        the hypothesis `a Mem A` the equation does not close."""
        from repl.repl import Repl
        repl = Repl()
        repl.cmd_theory('set')
        repl.cmd_var("A 'a set")
        repl.cmd_var("a 'a")
        repl.cmd_goal('insert a (delete A a) = A')
        gaps_before = repl.sps.num_gaps
        repl.run_line('← refl goal=0')
        self.assertTrue(repl.failed)
        self.assertEqual(repl.sps.num_gaps, gaps_before)

    def testFiniteNotDerivableFromVar(self):
        """`finite A` holds for no arbitrary A: the insert lemma cannot
        close it."""
        from repl.repl import Repl
        repl = Repl()
        repl.cmd_theory('set')
        repl.cmd_var("A 'a set")
        repl.cmd_var("a 'a")
        repl.cmd_goal('finite A')
        gaps_before = repl.sps.num_gaps
        repl.run_line('← rule finite_insert_imp goal=0')
        self.assertTrue(repl.failed)
        self.assertEqual(repl.sps.num_gaps, gaps_before)

    def testCardInsertNeedsNonMem(self):
        """`card (insert a A) = Suc (card A)` needs `~(a Mem A)` as well as
        `finite A`; the finiteness fact alone leaves `~(a Mem A)` on the
        fact's premise, so the goal stays open."""
        from repl.repl import Repl
        repl = Repl()
        repl.cmd_theory('set')
        repl.cmd_var("A 'a set")
        repl.cmd_var("a 'a")
        repl.cmd_goal('finite A --> card (insert a A) = Suc (card A)')
        repl.run_line('← intro goal=0')
        gaps_before = repl.sps.num_gaps
        repl.run_line('→ forward card_insert goal=2 facts=[1]')
        self.assertEqual(repl.sps.num_gaps, gaps_before)

    def testInsertSubsetNeedsSubsetHypothesis(self):
        """`insert x A Sub B` needs `A Sub B` as well as `x Mem B`: the
        element hypothesis alone leaves the subset premise undischarged."""
        from repl.repl import Repl
        repl = Repl()
        repl.cmd_theory('set')
        repl.cmd_var("A 'a set")
        repl.cmd_var("B 'a set")
        repl.cmd_var("x 'a")
        repl.cmd_goal('x Mem B --> insert x A Sub B')
        repl.run_line('← intro goal=0')
        gaps_before = repl.sps.num_gaps
        repl.run_line('→ forward insert_subset_imp goal=2 facts=[1]')
        self.assertEqual(repl.sps.num_gaps, gaps_before)


if __name__ == '__main__':
    unittest.main()
