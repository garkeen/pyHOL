# Author: Bohua Zhan

from kernel.type import TConst, TFun, BoolType
from syntax.numeral import NatType
from kernel.term import Term, Var, Const, Lambda, Inst, Bound
from syntax.logicops import true
from kernel.thm import Thm
from kernel.macro import Macro
from kernel.theory import register_macro
from tactic.goal import Goal
from theories.nat import util_nat as nat
from theories.nat import conv as nat_conv
from theories.function import conv as function_conv
from theories.logic.logic import norm_bool_expr
from core.conv import arg_conv, then_conv, top_conv, beta_conv, beta_norm_conv, binop_conv, \
    every_conv, rewr_conv, assums_conv, beta_norm
from kernel.proofterm import ProofTerm, eval_macro
from core.logic import apply_theorem
from tactic.steps import Tactic
from syntax import pprint, settings
from core.method import Method, register_method, register_macro_method


"""Automation for Hoare logic."""

def comT(T):
    return TConst("com", T)

def Skip(T):
    return Const("skip", comT(T))

def AssignV(T):
    return Const("assign_v", TFun(TFun(T, NatType), TFun(TFun(T, NatType), comT(T))))

def AssignH(T):
    return Const("assign_h", TFun(TFun(T, NatType), TFun(TFun(T, NatType), comT(T))))

def Seq(T):
    return Const("Seq", TFun(comT(T), comT(T), comT(T)))

def Cond(T):
    return Const("Cond", TFun(TFun(T, BoolType), comT(T), comT(T), comT(T)))

def While(T):
    return Const("While", TFun(TFun(T, BoolType), TFun(T, BoolType), comT(T), comT(T)))

def Sem(T):
    return Const("sem", TFun(comT(T), T, T, BoolType))

def Valid(T):
    return Const("valid", TFun(TFun(T, BoolType), comT(T), TFun(T, BoolType), BoolType))

def Entail(T):
    return Const("entail", TFun(TFun(T, BoolType), TFun(T, BoolType), BoolType))

# Normalize evaluation of function as well as arithmetic.
norm_cv = then_conv(top_conv(function_conv.fun_upd_eval_conv()), nat_conv.norm_full())

# Normalize a condition.
norm_cond_cv = every_conv(
    norm_cv,
    top_conv(nat_conv.nat_eq_conv()),
    norm_bool_expr()
)

def eval_Sem(c, st):
    """Evaluates the effect of program c on state st."""
    T = st.get_type()
    if c.is_const("skip"):
        return apply_theorem("sem_skip", inst=Inst(s=st))
    elif c.is_comb("assign_v", 2):
        a, b = c.args
        pt = apply_theorem("sem_assign_v", inst=Inst(a=a, b=b, st=st))
        return pt.on_arg(arg_conv(norm_cv))
    elif c.is_comb("assign_h", 2):
        a, b = c.args
        pt = apply_theorem("sem_assign_h", inst=Inst(a=a, b=b, st=st))
        return pt.on_arg(arg_conv(norm_cv))
    elif c.is_comb("Seq", 2):
        c1, c2 = c.args
        pt1 = eval_Sem(c1, st)
        pt2 = eval_Sem(c2, pt1.prop.arg)
        pt = apply_theorem("sem_seq", pt1, pt2)
        return pt.on_arg(function_conv.fun_upd_norm_one_conv())
    elif c.is_comb("Cond", 3):
        b, c1, c2 = c.args
        b_st = beta_norm(b(st))
        b_eval = norm_cond_cv.get_proof_term(b_st)
        if b_eval.prop.arg == true:
            b_res = b_eval.on_prop(rewr_conv("eq_true", sym=True))
            pt1 = eval_Sem(c1, st)
            return apply_theorem("sem_if1", b_res, pt1, concl=Sem(T)(c, st, pt1.prop.arg))
        else:
            b_res = b_eval.on_prop(rewr_conv("eq_false", sym=True))
            pt2 = eval_Sem(c2, st)
            return apply_theorem("sem_if2", b_res, pt2, concl=Sem(T)(c, st, pt2.prop.arg))
    elif c.is_comb("While", 3):
        b, inv, body = c.args
        b_st = beta_norm(b(st))
        b_eval = norm_cond_cv.get_proof_term(b_st)
        if b_eval.prop.arg == true:
            b_res = b_eval.on_prop(rewr_conv("eq_true", sym=True))
            pt1 = eval_Sem(body, st)
            pt2 = eval_Sem(c, pt1.prop.arg)
            pt = apply_theorem("sem_while_loop", b_res, pt1, pt2,
                               concl=Sem(T)(c, st, pt2.prop.arg), inst=Inst(s3=pt1.prop.arg))
            return pt.on_arg(function_conv.fun_upd_norm_one_conv())
        else:
            b_res = b_eval.on_prop(rewr_conv("eq_false", sym=True))
            return apply_theorem("sem_while_skip", b_res, concl=Sem(T)(c, st, st))
    else:
        raise NotImplementedError


@register_macro('eval_Sem')
class eval_Sem_macro(Macro):
    """Prove a theorem of the form Sem com st st2."""
    def __init__(self):
        self.level = 10
        self.sig = Term
        self.limit = 'sem_assign_v'

    def can_eval(self, goal):
        if not isinstance(goal, Term):
            raise AssertionError("eval_Sem_macro: expect a Term goal, got %r" % (goal,))
        f, (com, st, st2) = goal.strip_comb()
        try:
            pt = eval_Sem(com, st)
        except NotImplementedError:
            return False
        return st2 == pt.prop.arg        

    def get_proof_term(self, args, pts):
        if len(pts) != 0:
            raise AssertionError("eval_Sem_macro: expect no premises, got %d" % len(pts))
        f, (com, st, st2) = args.strip_comb()
        pt = eval_Sem(com, st)
        if st2 != pt.prop.arg:
            raise AssertionError("eval_Sem_macro: wrong result. Expected %r, got %r" % (st2, pt.prop.arg))
        return pt


# Expose the eval_Sem macro as an interactive method (auto-generated;
# checked apply_macro entry point).
register_macro_method('eval_Sem', limit='sem_assign_v')


def compute_wp(T, c, Q):
    """Compute the weakest precondition for the given command
    and postcondition. Here c is the program and Q is the postcondition.
    The computation is by case analysis on the form of c. The function
    returns a proof term showing [...] |- Valid P c Q, where P is the
    computed precondition, and [...] contains the additional subgoals.

    """
    if c.is_const("skip"):  # Skip
        return apply_theorem("skip_rule", concl=Valid(T)(Q, c, Q))
    elif c.is_comb("assign_v", 2):  # AssignV a b
        a, b = c.args
        return apply_theorem("assign_v_rule", inst=Inst(a=a, b=b, P=Q))
    elif c.is_comb("assign_h", 2):  # AssignH a b
        a, b = c.args
        return apply_theorem("assign_h_rule", inst=Inst(a=a, b=b, P=Q))
    elif c.is_comb("Seq", 2):  # Seq c1 c2
        c1, c2 = c.args
        wp1 = compute_wp(T, c2, Q)  # Valid Q' c2 Q
        wp2 = compute_wp(T, c1, wp1.prop.args[0])  # Valid Q'' c1 Q'
        return apply_theorem("seq_rule", wp2, wp1)
    elif c.is_comb("Cond", 3):  # Cond b c1 c2
        b, c1, c2 = c.args
        wp1 = compute_wp(T, c1, Q)
        wp2 = compute_wp(T, c2, Q)
        res = apply_theorem("if_rule", wp1, wp2, inst=Inst(b=b))
        return res
    elif c.is_comb("While", 3):  # While b I c
        _, I, _ = c.args
        pt = apply_theorem("while_rule", concl=Valid(T)(I, c, Q))
        pt0 = ProofTerm.assume(pt.assums[0])
        pt1 = vcg(T, pt.assums[1])
        return pt.implies_elim(pt0, pt1)
    else:
        raise NotImplementedError

def vcg(T, goal):
    """Compute the verification conditions for the goal. Here the
    goal is of the form Valid P c Q. The function returns a proof term
    showing [] |- Valid P c Q.
    
    """
    P, c, Q = goal.args
    pt = compute_wp(T, c, Q)
    entail_P = ProofTerm.assume(Entail(T)(P, pt.prop.args[0]))
    return apply_theorem("hoare_pre_rule", entail_P, pt)

def vcg_norm(T, goal):
    """Compute vcg, then normalize the result into the form

    A_1 --> A_2 --> ... --> A_n --> Valid P c Q,

    where A_i are the normalized verification conditions.

    """
    pt = vcg(T, goal)
    for A in reversed(pt.hyps):
        pt = pt.implies_intr(A)

    # Normalize each of the assumptions
    return pt.on_prop(
        assums_conv(rewr_conv("entail_def")),
        assums_conv(beta_norm_conv()),
        assums_conv(top_conv(rewr_conv("state_reg_def_1"))),
        assums_conv(top_conv(rewr_conv("state_heap_def_1"))),
        assums_conv(top_conv(function_conv.fun_upd_eval_conv())))


@register_macro('vcg')
class vcg_macro(Macro):
    """Macro wrapper for verification condition generation.
    
    Compute the verification conditions for a hoare triple, then
    normalizes the verification conditions, finally uses the previous
    facts to discharge the verification conditions.
    
    """
    def __init__(self):
        self.level = 10
        self.sig = Term
        self.limit = 'while_rule'

    def get_proof_term(self, goal, pts):
        if not goal.is_comb("valid", 3):
            raise AssertionError("vcg_macro: expect a valid goal with 3 arguments, got %r" % (goal,))
        P, c, Q = goal.args

        # Obtain the theorem [...] |- Valid P c Q
        T = Q.get_type().domain_type()
        pt = vcg_norm(T, goal)

        # Discharge the assumptions using the previous facts
        return pt.implies_elim(*pts)

class vcg_tactic(Tactic):
    """Tactic corresponding to VCG macro."""
    def get_proof_term(self, *, args=None, prevs=None):
        goal = prevs[0].th
        prevs = prevs[1:]
        if not goal.prop.is_comb("valid", 3):
            raise AssertionError("vcg_tactic: expect a valid goal with 3 arguments, got %r" % (goal.prop,))
        P, c, Q = goal.prop.args

        T = Q.get_type().domain_type()
        pt = vcg_norm(T, goal.prop)

        ptAs = [Goal(A, goal.hyps).sorry() for A in pt.assums]
        return eval_macro("vcg", goal.prop, ptAs)


# Register vcg as a method so imp_compile can reference it
from core.method import register_method, Method
from syntax import pprint as _pprint

@register_method('vcg')
class vcg_method(Method):
    """VCG method: applies vcg_tactic to decompose a Valid goal into VCs."""
    is_auto = True
    description = 'Hoare logic VC generation'
    def __init__(self):
        self.sig = []
        self.limit = 'while_rule'

    def search(self, state, id, prevs):
        return []

    def display_step(self, state, data):
        return _pprint.N("VCG")

    def apply(self, state, id, data, prevs):
        state.apply_tactic(id, vcg_tactic())


def vcg_solve(goal):
    """Compute the verification conditions for a hoare triple, then
    solves the verification conditions using SMT.
    
    """
    if not goal.is_comb("valid", 3):
        raise AssertionError("vcg_solve: expect a valid goal with 3 arguments, got %r" % (goal,))
    P, c, Q = goal.args

    T = Q.get_type().domain_type()
    pt = vcg_norm(T, goal)
    vc_pt = [eval_macro("z3", vc, []) for vc in pt.assums]
    return eval_macro("vcg", goal, vc_pt)
