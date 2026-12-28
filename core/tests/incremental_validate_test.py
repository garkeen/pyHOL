"""Tests for incremental (cache-aware) verification.

Real source files are never edited: a source change is simulated by
mutating the parsed theory cache (which is exactly what differ, after a
reload, when a file changes).  tearDown re-validates the theory from
disk so the .json status cache is left truthful.

The method-layer import below is the assembly step, not a layer
dependency: core/verify takes its replay function from an injection
point (set_replay_fn), and method.stable_state is what registers it.
Tests are consumers and are exempt from the import-direction lints (see
core/tests/test_import_direction.py).
"""

import unittest
from unittest import mock

from core import basic, incremental, verify
import method.stable_state  # noqa: F401  (wires the replay pipeline)

F = 'logic_base'


class IncrementalTest(unittest.TestCase):
    def setUp(self):
        basic.load_metadata()
        for fn in basic.get_import_order([F]):
            basic.load_theory_cache(fn)

    def tearDown(self):
        basic.load_metadata()
        for fn in basic.get_import_order([F]):
            basic.load_theory_cache(fn)
        verify.validate_theory(F, force=True, trust=frozenset())

    def _thm_names(self, content):
        return [it.name for it in content if it.ty in ('thm', 'thm.ax')]

    def testFirstDiffIndex(self):
        self.assertEqual(incremental.first_diff_index(None, ['a']), 0)
        self.assertEqual(incremental.first_diff_index(['a', 'b'], ['a', 'b']), 2)
        self.assertEqual(incremental.first_diff_index(['a', 'b'], ['a', 'c']), 1)
        # Deletion: new is a prefix of old -> replay only the deleted tail.
        self.assertEqual(incremental.first_diff_index(['a', 'b', 'c'], ['a', 'b']), 2)

    def testSecondRunReusesCache(self):
        # Start from no cache so the first run must replay.
        import os
        path = basic.status_cache_file(F)
        if os.path.exists(path):
            os.remove(path)
        st1, _, info1 = verify.validate_theory_info(F, trust=frozenset())
        self.assertFalse(info1['reused'])
        st2, _, info2 = verify.validate_theory_info(F, trust=frozenset())
        self.assertTrue(info2['reused'])
        self.assertEqual(st1, st2)

    def testCacheHitDoesNotLoadTheory(self):
        """A full cache hit needs neither content nor basic.load_theory."""
        verify.validate_theory(F, trust=frozenset())
        # Metadata-only: the hit must not require loaded content.
        basic.theory_cache.clear()
        basic.load_metadata()
        real = basic.load_status_data(F)
        with mock.patch.object(
                basic, 'load_theory',
                side_effect=AssertionError('load_theory on cache hit')):
            statuses, errors, info = verify.validate_theory_info(
                F, trust=frozenset())
        self.assertTrue(info['reused'])
        self.assertEqual(statuses, real['theorems'])
        expected = {n: real.get('errors', {}).get(n)
                    for n in real['theorems']}
        self.assertEqual(errors, expected)
        for name, status in statuses.items():
            self.assertEqual(basic.statuses[name], status)
            self.assertEqual(basic.errors[name], expected[name])

    def testImportsEpochColdAndWarmMatch(self):
        """Header-only metadata and a loaded closure compute one epoch."""
        basic.theory_cache.clear()
        basic.load_metadata()
        cold = incremental.imports_epoch('option')
        for fn in basic.get_import_order(['option']):
            basic.load_theory_cache(fn)
        self.assertEqual(incremental.imports_epoch('option'), cold)

    def testCheckerEpochChangeInvalidatesCache(self):
        verify.validate_theory(F, trust=frozenset())
        with mock.patch.object(incremental, 'checker_epoch',
                               return_value='different-checker'):
            _, _, info = verify.validate_theory_info(F, trust=frozenset())
        self.assertFalse(info['reused'])
        # A different verifier forces a full replay, not suffix reuse.
        self.assertEqual(info['start'], 0)

    def testTailEditReplaysOnlyTail(self):
        verify.validate_theory(F, trust=frozenset())
        cache = basic.theory_cache[F]
        n = len(cache['item_hashes'])
        cache['item_hashes'] = cache['item_hashes'][:-1] + ['changed']
        cache['source_hash'] = 'mutated'
        real_hash = basic.source_hash
        with mock.patch.object(
                basic, 'source_hash',
                side_effect=lambda name: ('mutated' if name == F
                                          else real_hash(name))):
            _, _, info = verify.validate_theory_info(F, trust=frozenset())
        self.assertFalse(info['reused'])
        self.assertEqual(info['start'], n - 1)

    def testDeletedTheoremLosesItsVerdict(self):
        verify.validate_theory(F, trust=frozenset())
        cache = basic.theory_cache[F]
        names = self._thm_names(cache['content'])
        victim = names[-1]
        # Simulate deleting the last theorem (and anything after it).
        keep = max(i for i, it in enumerate(cache['content'])
                   if it.name == victim)
        cache['content'] = cache['content'][:keep]
        cache['item_hashes'] = cache['item_hashes'][:keep]
        cache['source_hash'] = 'mutated'

        real_hash = basic.source_hash
        with mock.patch.object(
                basic, 'source_hash',
                side_effect=lambda name: ('mutated' if name == F
                                          else real_hash(name))):
            statuses, _, info = verify.validate_theory_info(
                F, trust=frozenset())
        self.assertFalse(info['reused'])
        self.assertNotIn(victim, statuses)
        # Gone from the in-memory table and from the persisted cache.
        self.assertNotIn(victim, basic.get_all_statuses())
        self.assertNotIn(victim, basic.load_status_data(F).get('theorems', {}))

    def testImportsEpochExcludesOwnSource(self):
        # A file's own source hash must not move its imports epoch,
        # otherwise a local edit could never reuse a prefix.
        before = incremental.imports_epoch(F)
        basic.theory_cache[F]['source_hash'] = 'changed-own-source'
        self.assertEqual(incremental.imports_epoch(F), before)

    def testEmptyStatusCacheHitsWithoutLoading(self):
        """A verified file with no theorems needs no theory load on a hit."""
        verify.validate_theory('class', force=True, trust=frozenset())
        with mock.patch.object(
                basic, 'load_theory',
                side_effect=AssertionError('load_theory on empty hit')):
            statuses, errors, info = verify.validate_theory_info(
                'class', trust=frozenset())
        self.assertTrue(info['reused'])
        self.assertEqual(statuses, {})
        self.assertEqual(errors, {})

    def testForceReplaySharesOnePrefix(self):
        """A force replay loads the theory prefix once, not per theorem.

        The previous implementation called load_theory for every theorem
        with steps; the shared prefix must keep that count bounded while
        still judging every theorem (a later proof may cite an earlier
        one, so all VALID also exercises that the prefix was extended).
        """
        real_load = basic.load_theory
        with mock.patch.object(
                basic, 'load_theory', side_effect=real_load) as load:
            statuses, errors = verify.validate_theory(
                F, force=True, trust=frozenset())
        self.assertLessEqual(load.call_count, 1)
        self.assertEqual(set(statuses.values()), {'VALID', 'AXIOM'})
        self.assertTrue(all(error is None for error in errors.values()))

    def testSuffixReplayMatchesForce(self):
        """A suffix replay seeded from cache returns the full-run verdicts.

        The shared prefix starts at the first theorem after `start`, so
        definitions before it are loaded but not judged again; the
        statuses and errors must still equal a full force replay.
        """
        expected_statuses, expected_errors = verify.validate_theory(
            F, force=True, trust=frozenset())
        cache = basic.theory_cache[F]
        hashes = list(cache['item_hashes'])
        cut = len(hashes) // 2
        cache['item_hashes'] = hashes[:cut] + ['changed'] + hashes[cut + 1:]
        cache['source_hash'] = 'mutated'
        real_hash = basic.source_hash
        basic.statuses.clear()
        with mock.patch.object(
                basic, 'source_hash',
                side_effect=lambda name: ('mutated' if name == F
                                          else real_hash(name))):
            statuses, errors, info = verify.validate_theory_info(
                F, trust=frozenset())
        self.assertFalse(info['reused'])
        self.assertEqual(info['start'], cut)
        self.assertEqual(statuses, expected_statuses)
        for name, st in expected_statuses.items():
            self.assertEqual(basic.statuses.get(name), st)
        # Seed errors also cover theorem entries with no error slot in a
        # full run (axioms and unproved entries), so only the values that
        # the full run records are compared.
        self.assertEqual({name: errors.get(name) for name in expected_errors},
                         expected_errors)

    def testReplayTheoryReloadRebuildsPrefix(self):
        """A replay that replaces theory.thy must not be extended.

        z3 proof reconstruction loads another theory mid-replay.  The
        validation loop must rebuild its prefix at the next theorem
        instead of applying the next item to the replacement, and every
        theorem still has to be judged.
        """
        real_replay = verify._replay
        fired = []

        def replay_then_reload(item, name, trust=frozenset()):
            if not fired:
                fired.append(name)
                basic.load_theory(F)
            return real_replay(item, name, trust=trust)

        with mock.patch.object(verify, '_replay',
                               side_effect=replay_then_reload):
            statuses, errors = verify.validate_theory(
                F, force=True, trust=frozenset())
        self.assertTrue(fired)
        self.assertEqual(set(statuses.values()), {'VALID', 'AXIOM'})
        self.assertTrue(all(error is None for error in errors.values()))


class ImportsEpochSourceTest(unittest.TestCase):
    """An upstream *content* change must move a downstream file's epoch.

    The epoch used to hash the import names only, so editing an upstream
    .pyhol changed nothing downstream and a single-file validation
    reported a stale VALID. Real files are never edited here: an upstream
    edit is simulated by mutating the upstream source hash in the parsed
    cache, which is exactly what differs after a reload.
    """

    UP = 'logic_base'
    DOWN = 'option'

    def _reload(self):
        basic.load_metadata()
        for fn in basic.get_import_order([self.DOWN]):
            basic.load_theory_cache(fn)

    def setUp(self):
        self._reload()

    def tearDown(self):
        # Leave the in-memory cache and the .json status cache truthful.
        self._reload()
        verify.validate_theory(self.DOWN, force=True, trust=frozenset())

    def _patched_upstream_hash(self):
        """Edit the upstream file on disk, simulated at the hash API."""
        real_hash = basic.source_hash

        def fake(name):
            if name == self.UP:
                return 'mutated-upstream'
            return real_hash(name)

        return mock.patch.object(basic, 'source_hash', side_effect=fake)

    def testUpstreamSourceChangeMovesEpoch(self):
        before = incremental.imports_epoch(self.DOWN)
        with self._patched_upstream_hash():
            self.assertNotEqual(incremental.imports_epoch(self.DOWN), before)

    def testUpstreamSourceChangeForcesDownstreamReplay(self):
        verify.validate_theory(self.DOWN, trust=frozenset())
        with self._patched_upstream_hash():
            _, _, info = verify.validate_theory_info(
                self.DOWN, trust=frozenset())
            self.assertFalse(info['reused'])


if __name__ == '__main__':
    unittest.main()
