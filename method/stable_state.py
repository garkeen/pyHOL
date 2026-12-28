"""Stable-ID proof state adapter.

Wraps the positional-ID ProofState with a stable #[N] ID layer.
The kernel stays unchanged; this module translates stable <-> positional
at the API boundary.

Key mapping: th2sid (Thm value -> stable int). Items are tracked by their
Thm (proposition + hyps), which is stable across goal->fact transitions.
"""

from typing import List, Dict, Optional, Tuple
from copy import copy
import traceback

from kernel.term import Term, Var
from kernel.thm import Thm
from kernel.proof import Proof, ItemID, ProofStateException
from kernel.proofterm import ProofTerm
from kernel import theory
from syntax import parser, printer
from syntax.settings import global_setting
from method.methods.core import ProofState, apply_method
from core.method import get_method_sig, get_method_list_params, get_method_meta
from core.method import global_methods
from core import method as core_method
from tactic import steps as tactic
from core import context
from tactic.goal import Goal
from syntax.logicops import strip_exists

# Items with these rules carry no new goal/fact content: they only
# reference already-registered lines. They get a positional ItemID for
# display, but no stable ID of their own.
_SKIP_RULES = {'intros', 'auto_close'}

# Compatibility views of the method classes' direction metadata.  They are
# derived, not a second name table: adding a method or changing its
# `directions` attribute updates these automatically.
BACKWARD = {name for name, method in global_methods.items()
            if 'backward' in getattr(method, 'directions', ('backward',))}
FORWARD = {name for name, method in global_methods.items()
           if 'forward' in getattr(method, 'directions', ('backward',))}

def _method_directions(sig: dict) -> dict:
    """Classify each available method for the frontend method picker.

    Returns {name: [direction, ...]} with direction one of:
    * 'backward' -- consumes a goal (rule/intro/cases/.../accept/auto and
      goal-directed domain macro methods like nat_norm);
    * 'forward'  -- consumes facts, no goal (forward/rewrite/inst);
    * 'direct'   -- structural (cut/var/elim).
    Dual-mode methods (rewrite/inst) list both 'backward' and 'forward'
    and appear in both groups.  Only methods in ``sig`` (already
    limit-filtered) are included, so the picker can never offer an
    unavailable method.
    """
    res = {}
    for name in sig:
        method = global_methods.get(name)
        directions = getattr(method, 'directions', ('backward',))
        res[name] = list(directions)
    return res


def _trackable(item):
    return item.th is not None and item.rule not in _SKIP_RULES


def _traverse(prf):
    """Yield all ProofItems depth-first."""
    for item in prf.items:
        yield item
        if item.subproof:
            yield from _traverse(item.subproof)


def _fuzzy_prevs(prevs, method):
    """Enumerate the fuzzy fact orders a method is offered.

    Largest subsets first, then itertools combinations/permutations in
    their natural order, excluding the exact order already tried. A
    method may declare max_prevs to cap the subset size (it accepts at
    most that many facts); methods with no_order never reach here.
    """
    import itertools

    n = len(prevs)
    max_prevs = getattr(method, 'max_prevs', None)
    top = n if max_prevs is None else min(n, max_prevs)
    for k in range(top, 0, -1):
        for comb in itertools.combinations(prevs, k):
            for perm in itertools.permutations(comb):
                if k == n and list(perm) == prevs:
                    continue  # already in exact
                yield list(perm)


class StableProofState:
    """Proof state with stable #[N] IDs, wrapping positional ProofState."""

    def __init__(self):
        self.state = ProofState()
        self.th2sid: Dict[Thm, int] = {}
        self.next_sid = 1
        self.rpt = None
        self.trust = frozenset()
        # The last failed step and the exception behind it.  Replay callers
        # that keep going on failure still need the reason when the proof is
        # rejected, instead of only the fact that it was.
        self.last_error = None

    def _failed(self, step, error):
        self.last_error = (step, error, traceback.format_exc())
        return False

    def _failed_message(self, step, message):
        self.last_error = (step, ProofStateException(message), message)
        return False

    def _ensure_sid(self, th: Thm) -> int:
        if th not in self.th2sid:
            self.th2sid[th] = self.next_sid
            self.next_sid += 1
        return self.th2sid[th]

    def set_trust(self, trust):
        """Set the session trust set (audit §7.1): names of computation
        oracle macros admitted to evaluate. Propagates to the wrapped
        ProofState so every internal verify() uses it."""
        self.trust = frozenset(trust)
        self.state.trust = self.trust
        self.state._invalidate_verify()

    def _build_sid_maps(self) -> Tuple[Dict[str, int], Dict[int, str], Dict[int, str]]:
        """Build positional<->stable maps.

        When an open sorry goal and a closed line share the same Thm
        (e.g. rewriting a goal away and back), goal lookups must resolve
        to an open goal while fact lookups resolve to a non-sorry line.
        """
        pos2sid = {}
        goal_sid2pos = {}
        fact_sid2pos = {}
        for item in _traverse(self.state.prf):
            if not _trackable(item):
                continue
            pos = str(item.id)
            sid = self._ensure_sid(item.th)
            pos2sid[pos] = sid
            if item.rule == 'sorry':
                goal_sid2pos[sid] = pos
            else:
                fact_sid2pos[sid] = pos
        fallback = {v: k for k, v in pos2sid.items()}
        for sid, pos in fallback.items():
            goal_sid2pos.setdefault(sid, pos)
            fact_sid2pos.setdefault(sid, pos)
        return pos2sid, goal_sid2pos, fact_sid2pos

    def _build_pos2sid(self) -> Dict[str, int]:
        """Build positional-ID -> stable-ID mapping by traversing proof tree."""
        return self._build_sid_maps()[0]

    def _find_new_items(self, old_ths: set = None) -> List[Tuple[int, Thm]]:
        """Find items whose th is not yet registered (or not in old_ths)."""
        new_items = []
        seen = set()
        for item in _traverse(self.state.prf):
            if not _trackable(item):
                continue
            already = item.th in old_ths if old_ths is not None else item.th in self.th2sid
            if not already:
                sid = self._ensure_sid(item.th)
                if sid not in seen:
                    seen.add(sid)
                    new_items.append((sid, item.th))
        return new_items

    @classmethod
    def create(cls, prop_str, vars_dict=None, trust=frozenset()) -> 'StableProofState':
        """Create initial state: #0 = full proposition (no implicit splitting).

        trust -- session trust set for computation-oracle macros
        (audit §7.1); empty by default (reject every oracle).
        """
        sps = cls()
        sps.set_trust(trust)
        # Set up context variables
        if vars_dict:
            from kernel.type import Type
            for nm, T_val in vars_dict.items():
                if isinstance(T_val, str):
                    T = parser.parse_type(T_val)
                else:
                    T = T_val  # already a Type object
                context.ctxt.vars[nm] = T
                sps.state.vars.append(Var(nm, T))

        prop = context.parse_term(prop_str) if isinstance(prop_str, str) else prop_str
        sps.state.prf = Proof()
        th0 = Goal(prop).th
        sps.state.prf.add_item(0, 'sorry', th=th0)
        sps.state.verify(compute_only=True)
        sps.th2sid[th0] = 0
        return sps

    def replay(self, steps: List[dict]) -> bool:
        """Replay old-format steps (with positional goal_id/fact_ids).

        Used for loading saved proofs that haven't been converted yet.
        Returns True on success.
        """
        for step in steps:
            try:
                apply_method(self.state, step)
                self.state.verify(compute_only=True)
                self._find_new_items()
            except Exception as error:
                return self._failed(step, error)
        return True

    def replay_new(self, new_steps: list) -> bool:
        """Replay new-format steps (NewStep objects with stable IDs).

        Returns True on success.
        """
        for ns in new_steps:
            if not self.apply_method_new(ns):
                return False
        return True

    def _apply_new_ids(self, new_items, new_ids):
        """Honor this step's recorded `new_ids` annotation.

        The annotation records the stable IDs the step produced when the
        proof was exported. A replay can create a different number of
        items -- a statement that gained a class premise makes `intro`
        create one more fact, a proposition already in scope is not
        created twice -- so the recorded IDs are aligned by *creation
        order*: item i gets the i-th recorded ID. Requiring the two
        counts to be equal instead would drop the whole annotation over
        one extra item, and renumber this step (and hence every literal
        ID a later step references) by accident.

        Items the annotation does not cover keep their auto-assigned ID
        when it is free; otherwise they get a fresh one above every ID in
        use, so alignment can never leave two items sharing an ID.

        new_items -- [(auto_sid, th)] in creation order.
        """
        if not new_ids:
            return
        own = {th for _, th in new_items}
        if not own:
            # A step can carry an annotation and still create nothing
            # (the recorded item is already in scope); there is nothing
            # to align.
            return
        taken = {sid for th, sid in self.th2sid.items() if th not in own}
        taken.update(new_ids)
        fresh = max(taken | {self.next_sid - 1}) + 1
        assign = {}
        for i, (auto_sid, th) in enumerate(new_items):
            if i < len(new_ids):
                assign[th] = new_ids[i]
            elif auto_sid in taken:
                assign[th] = fresh
                fresh += 1
            else:
                assign[th] = auto_sid
        for th, sid in assign.items():
            self.th2sid[th] = sid
        self.next_sid = max(self.next_sid, max(assign.values()) + 1)

    def apply_method_new(self, ns) -> bool:
        """Apply a single new-format step (stable IDs).

        ns has: method_name, args (dict), goal (int), facts (list of int), new_ids (list of int)
        Returns True on success.
        """
        # Build pos <-> sid maps
        _, goal_sid2pos, fact_sid2pos = self._build_sid_maps()

        # Translate stable IDs to positional
        goal = ns.goal
        if goal is None:
            # Forward step without a goal: insert at the first open goal
            goal = self._find_insertion_point(list(ns.facts))
            if goal is None:
                return self._failed_message(
                    ns, 'no insertion point for facts %s' % ns.facts)
        goal_pos = goal_sid2pos.get(goal)
        if goal_pos is None:
            return self._failed_message(
                ns, 'goal sid %r not found; live sids=%s'
                % (goal, sorted(goal_sid2pos)))

        fact_pos = []
        for f in ns.facts:
            fp = fact_sid2pos.get(f)
            if fp is None:
                return self._failed_message(
                    ns, 'fact sid %r not found; live sids=%s'
                    % (f, sorted(fact_sid2pos)))
            fact_pos.append(fp)

        # Build step dict for apply_method
        step_dict = {'method_name': ns.method_name, 'goal_id': goal_pos}
        if fact_pos:
            step_dict['fact_ids'] = fact_pos
        step_dict.update(ns.args)

        try:
            apply_method(self.state, step_dict)
            self.state.verify(compute_only=True)
        except Exception as error:
            return self._failed(ns, error)

        # Assign stable IDs to new items
        new_items = self._find_new_items()

        # If new_ids provided, override auto-assigned IDs
        self._apply_new_ids(new_items, ns.new_ids)

        return True

    def apply_method_dict(self, step: dict, *, strict: bool = False) -> bool:
        """Apply a method from a plain dict with stable IDs.

        step keys: method_name, args (dict), goal (int), facts (list[int]),
                   new_ids (list[int], optional, for replay)
        strict -- on failure, raise the underlying exception instead of
                  returning False.  Replay uses the default (False) to
                  report a terse "replay failed"; the REPL passes True so
                  the caller sees which step failed and why.
        """
        _, goal_sid2pos, fact_sid2pos = self._build_sid_maps()

        goal = step.get('goal')
        if goal is None:
            # Forward step without a goal: insert at the first open goal
            # that can depend on all facts.
            goal = self._find_insertion_point(step.get('facts', []))
            if goal is None:
                if strict:
                    raise ProofStateException(
                        'no insertion point for facts %s' % step.get('facts'))
                return self._failed_message(
                    step, 'no insertion point for facts %s' % step.get('facts'))
        goal_pos = goal_sid2pos.get(goal)
        if goal_pos is None:
            if strict:
                raise ProofStateException(
                    'goal sid %r not found; live sids=%s'
                    % (goal, sorted(goal_sid2pos)))
            return self._failed_message(
                step, 'goal sid %r not found; live sids=%s'
                % (goal, sorted(goal_sid2pos)))

        fact_pos = []
        for f in step.get('facts', []):
            fp = fact_sid2pos.get(f)
            if fp is None:
                if strict:
                    raise ProofStateException(
                        'fact sid %r not found; live sids=%s'
                        % (f, sorted(fact_sid2pos)))
                return self._failed_message(
                    step, 'fact sid %r not found; live sids=%s'
                    % (f, sorted(fact_sid2pos)))
            fact_pos.append(fp)

        step_dict = {'method_name': step['method_name'], 'goal_id': goal_pos}
        if fact_pos:
            step_dict['fact_ids'] = fact_pos
        # Copy all extra keys (flat args at top level + nested args dict)
        for k, v in step.items():
            if k not in ('method_name', 'goal', 'facts', 'new_ids', 'new_items', 'args'):
                step_dict[k] = v
        args = step.get('args', {})
        for k, v in args.items():
            step_dict[k] = v

        try:
            apply_method(self.state, step_dict)
            self.state.verify(compute_only=True)
        except Exception as error:
            if strict:
                raise
            return self._failed(step, error)

        new_items = self._find_new_items()

        # Override IDs if new_ids provided
        self._apply_new_ids(new_items, step.get('new_ids', []))
        return True

    def _find_insertion_point(self, fact_sids: list) -> Optional[int]:
        """Find the stable ID of the first sorry after the last fact."""
        _, _, fact_sid2pos = self._build_sid_maps()

        # Find positional IDs of facts
        fact_positions = []
        for fsid in fact_sids:
            pos = fact_sid2pos.get(fsid)
            if pos is not None:
                fact_positions.append(ItemID(pos))

        if not fact_positions:
            # Find first sorry
            for item in _traverse(self.state.prf):
                if item.rule == 'sorry' and _trackable(item):
                    return self._ensure_sid(item.th)
            return None

        # Find the last fact by tree order, then find next sorry after it
        last_fact = max(fact_positions, key=lambda x: x.id)
        for item in _traverse(self.state.prf):
            if item.rule == 'sorry' and _trackable(item):
                # Check if this sorry can depend on all facts
                try:
                    if all(item.id.can_depend_on(fid) for fid in fact_positions):
                        return self._ensure_sid(item.th)
                except Exception:
                    pass
        return None

    def apply_method_raw(self, step_dict: dict) -> Optional[List[Tuple[int, Thm]]]:
        """Apply a method with positional IDs (for backward compat).

        Returns list of (sid, th) for new items, or None on failure.
        """
        old_ths = set(self.th2sid.keys())
        try:
            apply_method(self.state, step_dict)
            self.state.verify(compute_only=True)
        except Exception as error:
            self._failed(step_dict, error)
            return None
        return self._find_new_items(old_ths)

    def verify(self, *, no_gaps=False, trust=None):
        """Full verification of the proof state (audit §7.1).

        trust=None (default) uses the session trust set; an explicit
        argument overrides it for this call only.
        """
        self.rpt = None
        if trust is not None:
            return self.state.verify(no_gaps=no_gaps, trust=trust)
        return self.state.verify(no_gaps=no_gaps)

    @property
    def num_gaps(self):
        if self.state.rpt is None or self.state._verify_dirty:
            self.state.verify(compute_only=True)
        return len(self.state.rpt.gaps)

    def get_open_goals(self) -> List[Tuple[int, Thm]]:
        """Return (sid, th) for all sorry items."""
        goals = []
        for item in _traverse(self.state.prf):
            if item.rule == 'sorry' and _trackable(item):
                sid = self._ensure_sid(item.th)
                goals.append((sid, item.th))
        return goals

    def json_data(self) -> dict:
        """Export proof state with stable IDs for frontend."""
        with global_setting(unicode=True):
            vars = {v.name: printer.print_type(v.T) for v in self.state.vars}
            proof_lines = self._export_proof_lines()
            # Print open goals under the same setting as the proof lines,
            # otherwise the two render in different notation (--> vs ⟶).
            open_goals = [{'sid': sid, 'prop': printer.print_term(th.prop)}
                          for sid, th in self.get_open_goals()]

        # Ensure rpt is computed
        if self.state.rpt is None or self.state._verify_dirty:
            self.state.verify(compute_only=True)

        sig = get_method_sig()
        meta = get_method_meta()
        from core.verify import COMPUTATION_ORACLES
        return {
            'vars': vars,
            'proof': proof_lines,
            'num_gaps': len(self.state.rpt.gaps),
            'method_sig': sig,
            'method_list_params': get_method_list_params(),
            'method_direction': _method_directions(sig),
            'method_meta': meta,
            'open_goals': open_goals,
            # Trust set in effect for this session, and the canonical set
            # of computation oracles the UI offers.  Which oracles the
            # proof actually rests on is NOT available here: interactive
            # apply runs verify(compute_only=True), which skips the
            # independent replay that fills rpt.oracles.  Ask the
            # /api/v2/trust-report endpoint for that (full verify).
            'trust': sorted(self.trust),
            'known_oracles': sorted(COMPUTATION_ORACLES),
        }

    def _export_proof_lines(self) -> list:
        """Export proof tree as flat list with stable IDs."""
        lines = []
        for item in _traverse(self.state.prf):
            # An elim-rewired enclosing intros line (args non-empty: the
            # exists prop prepended by the elim method) auto-solves its
            # conclusion from the rewired prevs. Surface it as an
            # explicit obtain line (display only): the fresh variables
            # and the exists-body assumption, witnessed by the exists
            # fact. Plain intro intros lines (args None) are mechanical
            # frames and stay hidden.
            if item.rule == 'intros' and item.prevs and item.args:
                exists_prop = item.args[0]
                exists_vars, exists_body = strip_exists(exists_prop)
                exists_fact = None
                for prev_id in item.prevs:
                    try:
                        prev_item = self.state.prf.find_item(prev_id)
                        if _trackable(prev_item) and prev_item.th is not None \
                                and prev_item.th.prop == exists_prop:
                            exists_fact = self._ensure_sid(prev_item.th)
                            break
                    except ProofStateException:
                        pass
                with global_setting(unicode=True):
                    obtain_args = ' '.join(v.name for v in exists_vars) \
                        + ' where ' + printer.print_term(exists_body)
                lines.append({
                    'id': str(item.id),
                    'sid': self._ensure_sid(item.th),
                    'rule': 'obtain',
                    'args': obtain_args,
                    'prevs': [exists_fact] if exists_fact is not None else [],
                    'th': printer.print_term(item.th.prop),
                    'is_goal': False,
                    'goal_pos': True,
                    'indent': len(item.id.id),
                })
                continue

            # Explicit closure lines (auto_close) are part of the
            # immutable-line model: they must be visible. They carry no
            # new content (same th as the closed goal, no new sid).
            # Manual closures (the user's apply_prev) display as
            # apply_prev, automatic ones as auto_close.
            if item.rule == 'auto_close':
                meta = self.state.line_meta.get(str(item.id), {})
                prev_sids = []
                for prev_id in item.prevs:
                    try:
                        prev_item = self.state.prf.find_item(prev_id)
                        if _trackable(prev_item):
                            prev_sids.append(self._ensure_sid(prev_item.th))
                    except ProofStateException:
                        pass
                with global_setting(unicode=True):
                    th_str = printer.print_term(item.th.prop) if item.th else ''
                    case_str = ' & '.join(printer.print_term(t) for t in meta['case']) \
                        if meta.get('case') else None
                lines.append({
                    'id': str(item.id),
                    'sid': self._ensure_sid(item.th),
                    'rule': 'apply_prev' if meta.get('manual') else 'auto_close',
                    'args': '',
                    'prevs': prev_sids,
                    'th': th_str,
                    'is_goal': False,
                    'goal_pos': True,
                    'origin': meta.get('origin'),
                    'case': case_str,
                    'indent': len(item.id.id),
                })
                continue

            if not _trackable(item):
                continue
            sid = self._ensure_sid(item.th)
            meta = self.state.line_meta.get(str(item.id), {})
            prev_sids = []
            for prev_id in item.prevs:
                try:
                    prev_item = self.state.prf.find_item(prev_id)
                    if _trackable(prev_item):
                        prev_sids.append(self._ensure_sid(prev_item.th))
                except ProofStateException:
                    pass

            with global_setting(unicode=True):
                th_str = printer.print_term(item.th.prop) if item.th else ''
                case_str = ' & '.join(printer.print_term(t) for t in meta['case']) \
                    if meta.get('case') else None

            lines.append({
                'id': str(item.id),
                'sid': sid,
                'rule': item.rule,
                'args': self._serialize_args(item.args),
                'prevs': prev_sids,
                'th': th_str,
                'is_goal': item.rule == 'sorry',
                'goal_pos': not meta.get('fact', False),
                'origin': meta.get('origin'),
                'case': case_str,
                'indent': len(item.id.id),
            })
        return lines

    def _translate_search_result(self, r: dict, pos2sid: dict) -> dict:
        """Translate positional IDs in search results to stable IDs.
        Also serialize Term objects to strings for JSON."""
        r = dict(r)  # copy
        # fact_ids (positional) -> facts (stable)
        if 'fact_ids' in r:
            r['facts'] = [pos2sid.get(str(fid), fid) if isinstance(fid, str) else fid
                          for fid in r['fact_ids']]
            del r['fact_ids']
        # goal_id (positional) -> goal (stable)
        if 'goal_id' in r:
            r['goal'] = pos2sid.get(str(r['goal_id']), r['goal_id'])
            del r['goal_id']
        # Serialize Term objects to strings
        from kernel.term import Term
        from kernel.thm import Thm
        with global_setting(unicode=True):
            for k, v in list(r.items()):
                if isinstance(v, Term):
                    r[k] = printer.print_term(v)
                elif isinstance(v, list):
                    r[k] = [printer.print_term(x) if isinstance(x, Term) else x for x in v]
                elif isinstance(v, Thm):
                    r[k] = printer.print_term(v.prop)
        return r

    def _serialize_args(self, args):
        """Serialize args for JSON."""
        if args is None:
            return None
        if isinstance(args, tuple):
            return [str(a) for a in args]
        return str(args)

    def search_backward(self, goal_sid: int, fact_sids: list) -> dict:
        """Backward search: find methods applicable to goal_sid.

        Exact results use the original fact order; fuzzy results cover
        other permutations and subsets (largest first).
        Returns {'results': [...], 'fuzzy': [...]}.
        """
        pos2sid, goal_sid2pos, fact_sid2pos = self._build_sid_maps()

        goal_pos = goal_sid2pos.get(goal_sid)
        if goal_pos is None:
            return {'results': [], 'fuzzy': []}

        fact_pos = [fact_sid2pos.get(f) for f in fact_sids]
        if any(f is None for f in fact_pos):
            return {'results': [], 'fuzzy': []}

        goal_id = ItemID(goal_pos)
        prevs = [ItemID(f) for f in fact_pos]

        results, fuzzy = [], []

        def collect(method_name, method_obj, perm_prevs, exact):
            try:
                search_res = method_obj.search(self.state, goal_id, perm_prevs)
            except Exception:
                return
            for r in search_res:
                r['method_name'] = method_name
                r['fact_ids'] = [str(p) for p in perm_prevs]
                try:
                    with global_setting(unicode=True):
                        r['_facts'] = [printer.print_term(self.state.get_proof_item(p).th.prop)
                                       for p in perm_prevs]
                except Exception:
                    r['_facts'] = []
                r['fuzzy'] = not exact
                tr = self._translate_search_result(r, pos2sid)
                (results if exact else fuzzy).append(tr)

        for method_name in core_method.global_methods:
            method = core_method.global_methods[method_name]
            if method_name not in BACKWARD:
                continue
            if method.limit is not None and not theory.thy.has_theorem(method.limit):
                continue
            collect(method_name, method, prevs, exact=True)
            if getattr(method, 'no_order', False):
                continue
            # Fuzzy: other permutations of all facts, then subsets, largest first
            for perm_prevs in _fuzzy_prevs(prevs, method):
                collect(method_name, method, perm_prevs, exact=False)

        # Exact-closure channel (C1): the global pattern net suggests
        # every theorem whose whole proposition matches the goal,
        # regardless of hint attributes. These apply via the accept
        # method (the only direct-closure method: premises discharged
        # from assumptions, or the C6 whole-proposition fallback).
        try:
            from core import search as fw_search
            goal_prop = self.state.get_proof_item(goal_id).th.prop
            existing = {(r.get('method_name'), r.get('theorem')) for r in results}
            for th_name in fw_search.exact_match_theorems(goal_prop):
                if ('accept', th_name) in existing:
                    continue
                try:
                    goal_pt = ProofTerm.atom(goal_id, self.state.get_proof_item(goal_id).th)
                    pt = tactic.accept().get_proof_term(args=th_name, prevs=[goal_pt])
                    results.append({'method_name': 'accept', 'theorem': th_name,
                                    'fact_ids': [str(p) for p in prevs],
                                    '_goal': [gap.prop for gap in pt.gaps],
                                    '_exact': True, 'fuzzy': False})
                except theory.ParameterQueryException as e:
                    results.append({'method_name': 'accept', 'theorem': th_name,
                                    'fact_ids': [str(p) for p in prevs],
                                    '_needs_params': list(e.params),
                                    '_exact': True, 'fuzzy': False})
                except Exception:
                    pass
        except Exception:
            pass

        return {'results': results, 'fuzzy': fuzzy}

    def search_forward(self, fact_sids: list) -> dict:
        """Forward search: find methods applicable to facts (no goal).

        Exact results use the original fact order; fuzzy results cover
        other permutations and subsets (largest first).
        Returns {'results': [...], 'fuzzy': [...]}.
        """
        pos2sid, _, fact_sid2pos = self._build_sid_maps()

        fact_pos = [fact_sid2pos.get(f) for f in fact_sids]
        if any(f is None for f in fact_pos):
            return {'results': [], 'fuzzy': []}

        prevs = [ItemID(f) for f in fact_pos]

        # Find insertion point (first sorry after last fact)
        if not prevs:
            # Find first sorry
            for item in self.state.prf.items:
                if item.rule == 'sorry':
                    prevs = []
                    break
            else:
                return {'results': [], 'fuzzy': []}

        results, fuzzy = [], []

        def collect(method_name, method_obj, perm_prevs, exact):
            try:
                search_res = method_obj.search(self.state, ItemID(0), perm_prevs)
            except Exception:
                return
            # Dual-mode methods contribute only their fact modes here.
            if method_name in ('rewrite', 'inst'):
                search_res = [r for r in search_res if r.get('target') == 'fact']
            for r in search_res:
                r['method_name'] = method_name
                r['fact_ids'] = [str(p) for p in perm_prevs]
                try:
                    with global_setting(unicode=True):
                        r['_facts'] = [printer.print_term(self.state.get_proof_item(p).th.prop)
                                       for p in perm_prevs]
                except Exception:
                    r['_facts'] = []
                r['fuzzy'] = not exact
                tr = self._translate_search_result(r, pos2sid)
                (results if exact else fuzzy).append(tr)

        for method_name in core_method.global_methods:
            method = core_method.global_methods[method_name]
            if method_name not in FORWARD:
                continue
            if method.limit is not None and not theory.thy.has_theorem(method.limit):
                continue
            collect(method_name, method, prevs, exact=True)
            if getattr(method, 'no_order', False):
                continue
            # Fuzzy: other permutations of all facts, then subsets, largest first
            for perm_prevs in _fuzzy_prevs(prevs, method):
                collect(method_name, method, perm_prevs, exact=False)
        return {'results': results, 'fuzzy': fuzzy}

# Wire the stable-ID replay into the core verify pipeline (audit §7.4):
# core.verify owns the four-state judgement and calls this
# injected function; the method layer must not be imported by core.
def _verify_replay(item, name, trust=frozenset()):
    vars_dict = dict(item.vars) if item.vars else {}
    sps = StableProofState.create(item.prop, vars_dict, trust=trust)
    for index, step in enumerate(item.steps, 1):
        if not sps.apply_method_dict(step):
            reason = ''
            if sps.last_error is not None:
                reason = ': %s' % sps.last_error[1]
            raise Exception('replay failed at step %d/%d (%s)%s'
                            % (index, len(item.steps),
                               step.get('method_name', '?'), reason))
    return sps.num_gaps

from core import verify as _verify_mod
_verify_mod.set_replay_fn(_verify_replay)
