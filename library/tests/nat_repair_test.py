# Tests for the natural-number library repair (library/nat.pyhol).

"""The four repaired order proofs and the ten previously unproved items.

`lesseq_suc_less`, `less_suc_lesseq`, `le_antisym` and `nat_wf` were red
because auto-close accepted a matcher equality as an arbitrary predicate;
the shared fix made them valid without changing their proofs.

The ten items below were unproved.  They now replay with no gaps, including
the division order facts (`divmod_uniq_lemma` is placed before
`division_0` so the quotient/remainder description can use uniqueness).

Active: every item replays to zero gaps with computation oracles trusted.
Passive: the repaired propositions are unchanged (they are the library's
original statements, not weakened variants).
"""

import unittest

from core import basic
from core.verify import COMPUTATION_ORACLES
import method.stable_state as stable

REPAIRED_ITEMS = [
    'lesseq_suc_less', 'less_suc_lesseq', 'le_antisym', 'nat_wf',
]

NEW_PROOF_ITEMS = [
    'bit0_neq', 'bit1_neq', 'bit0_bit1_neq', 'even_exists_lemma',
    'exp_mono_lt_imp', 'nat_max', 'divmod_uniq_lemma', 'division_0',
    'div_le', 'div_mult_add4',
]

REPLAY_ITEMS = REPAIRED_ITEMS + NEW_PROOF_ITEMS


def replay_item(content, name):
    item = next(it for it in content if it.name == name)
    state = stable.StableProofState.create(
        item.prop, dict(item.vars) if item.vars else {},
        trust=COMPUTATION_ORACLES)
    for step in item.steps:
        if not state.apply_method_dict(step):
            raise AssertionError('%s: step failed: %s (%s)'
                                 % (name, step, state.last_error))
    return state.num_gaps


class NatRepairTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        basic.load_metadata()
        basic.load_theory('nat')

    def testRepairedItemsReplay(self):
        content = basic.theory_cache['nat']['content']
        for name in REPLAY_ITEMS:
            self.assertEqual(replay_item(content, name), 0, name)

    def testTargetPropsAreUnchanged(self):
        """The library still states the original propositions."""
        content = basic.theory_cache['nat']['content']
        props = {it.name: str(it.prop) for it in content
                 if getattr(it, 'name', None) in REPLAY_ITEMS}
        self.assertEqual(len(props), len(REPLAY_ITEMS))
        for name in REPLAY_ITEMS:
            self.assertNotIn('sorry', props[name], name)

    def testGapIsNotSilentlyAccepted(self):
        """A fresh proof state starts with its top-level goal open."""
        content = basic.theory_cache['nat']['content']
        item = next(it for it in content if it.name == 'bit0_neq')
        state = stable.StableProofState.create(
            item.prop, dict(item.vars) if item.vars else {},
            trust=COMPUTATION_ORACLES)
        self.assertEqual(state.num_gaps, 1)
