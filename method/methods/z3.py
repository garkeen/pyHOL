# server/methods/z3.py - Z3 Method class
# Extracted from solvers/z3wrapper.py

from core.method import Method, register_method
from core.macro.z3 import backend as z3_backend
from kernel.term import Implies
from syntax import pprint


@register_method('z3')
class Z3Method(Method):
    """Method invoking SMT solver Z3."""
    is_auto = True
    priority = 30
    description = 'SMT solver (oracle)'
    def __init__(self):
        self.sig = []
        self.limit = None
        self.no_order = True

    def search(self, state, id, prevs, data=None):
        return []

    def display_step(self, state, data):
        return pprint.N("Apply Z3")

    def apply(self, state, id, data, prevs):
        if not z3_backend.z3_loaded:
            raise AssertionError("Z3 method: not installed")
        prev_ths = [state.get_proof_item(prev).th for prev in prevs]
        assms = [prev.prop for prev in prev_ths]

        cur_item = state.get_proof_item(id)
        if cur_item.rule != "sorry":
            raise AssertionError("introduction: id is not a gap")
        goal = cur_item.th.prop

        if z3_backend.check_z3 and not z3_backend.solve(Implies(*(assms + [goal]))):
            raise AssertionError(
                "Z3 method: not solved. oracle 守卫失败：目标未被求解器确认")
        # Checked channel: the z3 oracle macro enters the proof through
        # apply_macro (registry-validated level-0 oracle, audit 【D】);
        # no hand-written macro line here.
        state.apply_macro(id, 'z3', prevs=prevs)
