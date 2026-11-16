# theories/logic/macro.py - Domain-dependent macros (hardcode logic.pyhol theorem names)

from typing import List, Tuple

from kernel.type import TVar, TFun, TyInst, BoolType
from kernel import term
from kernel.term import Term, SVar, Var, Const, Abs, Inst, Implies, Lambda, Eq
from syntax.logicops import Not, And, Or, true, false, is_conj, is_disj, \
    strip_conj as _strip_conj_shallow
from kernel.thm import InvalidDerivationException
from kernel import theory
from kernel.theory import register_macro
from kernel.macro import Macro
from core.conv import Conv, then_conv, all_conv, arg_conv, binop_conv, rewr_conv, \
    top_conv, top_sweep_conv, beta_conv, beta_norm_conv, has_rewrite
from kernel.proofterm import ProofTerm, refl
from core import matcher
from util import name
from util import typecheck

from core.logic import apply_theorem, get_forall_names, strip_all_implies, \
    strip_conj, strip_disj


def imp_conj_proof(goal, pts):
    """Proof logic of imp_conj_macro: goal is of the form
    A_1 & ... & A_m --> B_1 & ... & B_n, where {A_1, ..., A_m} is a
    subset of {B_1, ..., B_n}."""
    dct = dict()

    def traverse_A(pt):
        # Given proof term showing a conjunction, put proof terms
        # showing atoms of the conjunction in dct.
        if is_conj(pt.prop):
            cur_pt = pt
            while is_conj(cur_pt.prop):
                pt1 = apply_theorem('conj_d1', cur_pt)
                traverse_A(pt1)
                cur_pt = apply_theorem('conj_d2', cur_pt)
            traverse_A(cur_pt)
        elif pt.prop == true:
            pass
        else:
            dct[pt.prop] = pt

    def traverse_C(t):
        # Return proof term with conclusion t
        if is_conj(t):
            ts = _strip_conj_shallow(t)
            pt = traverse_C(ts[-1])
            for sub_t in reversed(ts[:-1]):
                pt = apply_theorem('conj_i', traverse_C(sub_t), pt)
            return pt
        elif t == true:
            return apply_theorem('true_i')
        else:
            if t not in dct.keys():
                raise AssertionError('imp_conj_macro')
            return dct[t]

    A = goal.arg1
    traverse_A(ProofTerm.assume(A))
    return traverse_C(goal.arg).implies_intr(A)


@register_macro('imp_conj')
class imp_conj_macro(Macro):
    def __init__(self):
        self.level = 1
        self.sig = Term
        self.limit = None

    def get_proof_term(self, goal, pts):
        return imp_conj_proof(goal, pts)


def imp_disj_proof(goal, pts):
    """Proof logic of imp_disj_macro: goal is of the form
    A_1 | ... | A_m --> B_1 | ...| B_n, where {A_1, ..., A_m} is a
    subset of {B_1, ..., B_n}."""

    # Dictionary from B_i to B_i --> B_1 | ... | B_n
    pts_B = dict()

    # Fills up pts_B.
    def traverse_C(pt):
        if is_disj(pt.prop.arg1):
            pt1 = apply_theorem('disj_i1_syllogism', pt)
            pt2 = apply_theorem('disj_i2_syllogism', pt)
            traverse_C(pt1)
            traverse_C(pt2)
        else:
            pts_B[pt.prop.arg1] = pt

    # Use pts_B to prove the implication
    def traverse_A(t):
        if is_disj(t):
            pt1 = traverse_A(t.arg1)
            pt2 = traverse_A(t.arg)
            return apply_theorem('disj_e2', pt1, pt2)
        else:
            if t not in pts_B:
                raise AssertionError("imp_disj: %s not found in conclusion" % t)
            return pts_B[t]

    triv = apply_theorem('trivial', inst=Inst(A=goal.arg))
    traverse_C(triv)
    return traverse_A(goal.arg1)


@register_macro('imp_disj')
class imp_disj_macro(Macro):
    def __init__(self):
        self.level = 1
        self.sig = Term
        self.limit = None

    def get_proof_term(self, goal, pts):
        return imp_disj_proof(goal, pts)


def resolution_proof(arg, pts):
    """Proof logic of resolution_macro: input proof terms are
    A_1 | ... | A_m and B_1 | ... | B_n, where there is some i, j such
    that B_j = ~A_i or A_i = ~B_j."""

    # First, find the pair i, j such that B_j = ~A_i or A_i = ~B_j, the
    # variable side records the side of the positive literal.
    pt1, pt2 = pts
    disj1 = strip_disj(pt1.prop)
    disj2 = strip_disj(pt2.prop)

    side = None
    for i, t1 in enumerate(disj1):
        for j, t2 in enumerate(disj2):
            if t2 == Not(t1):
                side = 'left'
                break
            elif t1 == Not(t2):
                side = 'right'
                break
        if side is not None:
            break

    if side is None:
        raise AssertionError("resolution: literal not found")

    # If side is wrong, just swap:
    if side == 'right':
        return resolution_proof(arg, [pt2, pt1])

    # Move items i and j to the front
    disj1 = [disj1[i]] + disj1[:i] + disj1[i+1:]
    disj2 = [disj2[j]] + disj2[:j] + disj2[j+1:]

    from theories.logic.logic import imp_disj_iff, disj_norm
    eq_pt1 = imp_disj_iff(Eq(pt1.prop, Or(*disj1)))
    eq_pt2 = imp_disj_iff(Eq(pt2.prop, Or(*disj2)))
    pt1 = eq_pt1.equal_elim(pt1)
    pt2 = eq_pt2.equal_elim(pt2)

    if len(disj1) > 1 and len(disj2) > 1:
        pt = apply_theorem('resolution', pt1, pt2)
    elif len(disj1) > 1 and len(disj2) == 1:
        pt = apply_theorem('resolution_left', pt1, pt2)
    elif len(disj1) == 1 and len(disj2) > 1:
        pt = apply_theorem('resolution_right', pt1, pt2)
    else:
        pt = apply_theorem('neg_e', pt2, pt1)

    return pt.on_prop(disj_norm())


@register_macro('resolution')
class resolution_macro(Macro):
    def __init__(self):
        self.level = 1
        self.sig = None
        self.limit = 'resolution_right'

    def get_proof_term(self, arg, pts):
        return resolution_proof(arg, pts)
