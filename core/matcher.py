# Author: Bohua Zhan

"""Matching between two terms.

By default, all variables in the pattern can be instantiated.

"""
from copy import copy

from kernel.type import TFun, TypeMatchException
from kernel.term import Term, Var, Abs, Bound, Inst, Lambda, TermException
from kernel import term
from syntax import operator
from util import name


class MatchException(Exception):
    def __init__(self, trace):
        self.trace = trace

    def __str__(self):
        return self.get_trace()

    def get_trace(self):
        pat, t = self.trace[-1]
        trace = '\n'.join("%s --- %s" % (pat, t) for pat, t in self.trace)
        return "When matching %s with %s\nTrace:\n%s" % (pat, t, trace)


def is_pattern(t, matched_vars, bd_vars=None):
    """Test whether t is a matchable pattern, given the current instantiations."""
    if bd_vars is None:
        bd_vars = []
    if t.is_abs():
        return is_pattern(t.body, matched_vars, bd_vars)
    elif not t.is_comb():
        # Variables, constants and bound variables are always matchable
        # leaves; only an application needs the argument analysis.
        return True
    else:
        if t.head.is_svar() and t.head.name not in matched_vars:
            return all(arg.is_bound() or \
                       arg.is_svar() and arg.name in matched_vars or \
                       arg.is_var() and arg.name in bd_vars for arg in t.args) and \
                   len(set(t.args)) == len(t.args)
        else:
            return is_pattern_list(t.args, matched_vars, bd_vars)

def is_pattern_list(ts, matched_vars, bd_vars=None):
    """Test whether a list of ts can be matched."""
    if len(ts) == 0:
        return True
    elif len(ts) == 1:
        return is_pattern(ts[0], matched_vars, bd_vars)
    else:
        if is_pattern(ts[0], matched_vars):
            all_vars = list(set(matched_vars + [v.name for v in ts[0].get_svars()]))
            return is_pattern_list(ts[1:], all_vars, bd_vars)
        else:
            if not is_pattern_list(ts[1:], matched_vars, bd_vars):
                return False
            all_vars = list(set(matched_vars + [v.name for v in term.get_svars(ts[1:])]))
            return is_pattern(ts[0], all_vars, bd_vars)

def find_term(t, sub_t):
    if t == sub_t:
        return True
    if t.is_comb():
        return find_term(t.fun, sub_t) or find_term(t.arg, sub_t)
    if t.is_abs():
        return find_term(t.body, sub_t)
    return False


def subterms(t, include_root=True):
    """All subterms of t, root first."""
    res = [t] if include_root else []
    if t.is_comb():
        res.extend(subterms(t.fun))
        res.extend(subterms(t.arg))
    elif t.is_abs():
        res.extend(subterms(t.body))
    return res


def replace_subterm(t, old, new):
    """Replace the first occurrence of `old` in t by `new`."""
    if t == old:
        return new
    if t.is_comb():
        fun_t = replace_subterm(t.fun, old, new)
        if fun_t is not t.fun and fun_t != t.fun:
            return fun_t(t.arg)
        arg_t = replace_subterm(t.arg, old, new)
        if arg_t is not t.arg and arg_t != t.arg:
            return t.fun(arg_t)
        return t
    if t.is_abs():
        body_t = replace_subterm(t.body, old, new)
        if body_t is not t.body and body_t != t.body:
            return Abs(t.var_name, t.var_T, body_t)
        return t
    return t

def _check_match_args(pat, t, inst):
    if not isinstance(pat, Term):
        raise TypeError('first_order_match expects %s but got %s' % (Term, str(type(pat))))
    if not isinstance(t, Term):
        raise TypeError('first_order_match expects %s but got %s' % (Term, str(type(t))))
    if not isinstance(inst, Inst):
        raise TypeError('first_order_match expects %s but got %s' % (Inst, str(type(inst))))


def first_order_match(pat, t, inst=None):
    """First-order matching of pat with t.

    inst : optional Inst
        Existing instantiation. Default to empty instantiation.

    Both pat and t may contain schematic variables: the auto engine
    matches theorem schemas against schematic subgoals, so t is
    deliberately not required to be ground.  (An earlier note here
    suggested asserting that t has no svars; that precondition does not
    hold -- enabling it breaks auto's TacticException failure contract.)

    Return the new instantiation or throws MatchException. The input
    instantiation is guaranteed to be not modified.

    """
    if inst is None:
        inst = Inst()
    else:
        inst = copy(inst)  # do not modify input
    _check_match_args(pat, t, inst)
    return _first_order_match(pat, t, inst)


def _first_order_match(pat, t, inst):
    """Matching into an Inst owned by the caller (no copy, no type gate)."""
    # Trace of pattern and term, for debugging
    trace = []

    # List of replacements for bound variables
    bd_vars = []

    def match(pat, t):
        trace.append((pat, t))
        if pat.is_svar():
            if pat.head.name not in inst:
                # If we are in an abstraction, check t does not contain any
                # bound variables
                if bd_vars and t.has_vars(bd_vars):
                    raise MatchException(trace)
                # Check that types are compatible
                if pat.T is not None and t.get_type() is not None:
                    try:
                        pat.T.match_incr(t.get_type(), inst.tyinst)
                    except TypeMatchException:
                        raise MatchException(trace)
                inst[pat.head.name] = t
            else:
                if inst[pat.head.name] != t:
                    raise MatchException(trace)
        elif pat.is_comb() and pat.head.is_svar():
            # Case where the head of the function is a variable.
            if pat.head.name not in inst:
                # If the head variable is not instantiated, check that the
                # arguments are distinct, and each argument is either a
                # bound variable or a matched variable. In addition, all bound
                # variables appearing in t also appear as an argument.
                # If all conditions hold, assign appropriately.

                heuristic_match = False
                # Check each argument is either a bound variable or is a
                # schematic variable that is already matched.
                for v in pat.args:
                    if not (v in bd_vars or (v.is_svar() and v.name in inst)):
                        heuristic_match = True

                # Check arguments of pat are distinct.
                if len(set(pat.args)) != len(pat.args):
                    heuristic_match = True

                # Check t does not contain any extra bound variables.
                t_vars = t.get_vars()
                if any(v in t_vars and v not in pat.args for v in bd_vars):
                    heuristic_match = True

                if heuristic_match and try_context(pat, t):
                    trace.pop()
                    return

                if heuristic_match:
                    # Heuristic matching: peel extra curried arguments until
                    # pat.fun reaches pat.head, then bind pat.head to t.fun.
                    if t.is_comb():
                        if not pat.fun.is_svar():
                            match(pat.fun, t.fun)
                            match(pat.arg, t.arg)
                        else:
                            try:
                                pat.head.T.match_incr(t.fun.get_type(), inst.tyinst)
                            except TypeMatchException:
                                raise MatchException(trace)
                            inst[pat.head.name] = t.fun
                            match(pat.arg, t.arg)
                    else:
                        raise MatchException(trace)
                else:
                    # First, obtain and match the expected type of pat_T.
                    Tlist = []
                    for v in pat.args:
                        if v in bd_vars:
                            Tlist.append(v.T)
                        else:
                            Tlist.append(inst[v.name].get_type())
                    Tlist.append(t.get_type())
                    try:
                        pat.head.T.match_incr(TFun(*Tlist), inst.tyinst)
                    except TypeMatchException:
                        raise MatchException(trace)

                    # The instantiation of the head variable is computed by starting
                    # with t, then abstract each of the arguments.
                    inst_t = t
                    for v in reversed(pat.args):
                        if v in bd_vars:
                            if inst_t.is_comb() and inst_t.arg == v and v not in inst_t.fun.get_vars():
                                op_data = operator.get_info_for_fun(inst_t.head)
                                if inst_t.is_comb("IF", 3):
                                    inst_t = Lambda(v, inst_t) 
                                elif op_data is None:
                                    # inst_t is of the form f x, where x is the argument.
                                    # In this case, directly reduce to f.
                                    inst_t = inst_t.fun
                                elif op_data.arity == operator.BINARY and len(inst_t.args) == 2:
                                    inst_t = Lambda(v, inst_t)
                                else:
                                    inst_t = inst_t.fun
                            else:
                                # Otherwise, perform the abstraction.
                                inst_t = Lambda(v, inst_t)
                        else:
                            if v.name not in inst:
                                raise AssertionError(
                                    "matcher: variable %s is not instantiated" % v.name)
                            inst_v = inst[v.name]
                            if inst_t.is_comb() and inst_t.arg == inst_v and not find_term(inst_t.fun, inst_v):
                                inst_t = inst_t.fun
                            elif inst_v.is_var():
                                inst_t = Lambda(inst_v, inst_t)
                            else:
                                raise MatchException(trace)
                    inst[pat.head.name] = inst_t
            else:
                # If the head variable is already instantiated, apply the
                # instantiation onto the arguments, simplify using beta-conversion,
                # and match again.
                pat2 = inst[pat.head.name](*pat.args).beta_norm()
                match(pat2, t.beta_norm())
        elif pat.is_var() or pat.is_const():
            # The case where pat is a free variable, constant, or comes
            # from a bound variable.
            if pat.ty != t.ty or pat.name != t.name:
                raise MatchException(trace)
            else:
                try:
                    pat.T.match_incr(t.T, inst.tyinst)
                except TypeMatchException:
                    raise MatchException(trace)
        elif pat.is_comb():
            # In the combination case (where the head is not a variable),
            # match fun and arg.  For equality, match the left side first:
            # a higher-order context in the left side is what instantiates
            # the function variables its right side shares.
            if (pat.fun.is_comb() and pat.fun.fun.is_const()
                    and pat.fun.fun.name == 'equals'
                    and t.is_equals()):
                match(pat.fun.arg, t.fun.arg)
                match(pat.arg, t.arg)
                trace.pop()
                return
            if pat.ty != t.ty:
                raise MatchException(trace)
            if is_pattern(pat.fun, list(inst.keys()), bd_vars=[v.name for v in bd_vars]):
                match(pat.fun, t.fun)
                match(pat.arg, t.arg)
            else:
                match(pat.arg, t.arg)
                match(pat.fun, t.fun)
        elif pat.is_abs():
            # When pat is a lambda term, t must also be a lambda term.
            # Replace bound variable by a variable, then match the body.
            if t.is_abs():
                try:
                    pat.var_T.match_incr(t.var_T, inst.tyinst)
                except TypeMatchException:
                    raise MatchException(trace)
                T = pat.var_T.subst(inst.tyinst)
                inst.abs_name_inst[pat.var_name] = t.var_name

                var_names = [v.name for v in pat.body.get_vars() + t.body.get_vars()]
                nm = name.get_variant_name(pat.var_name, var_names)
                v = Var(nm, T)
                pat_body = pat.subst_type(inst.tyinst).subst_bound(v)
                t_body = t.subst_bound(v)
                bd_vars.append(v)
                match(pat_body, t_body)
                bd_vars.pop()
            else:
                tT = t.get_type()
                if not tT.is_fun():
                    raise MatchException(trace)
                try:
                    pat.var_T.match_incr(tT.domain_type(), inst.tyinst)
                except TypeMatchException:
                    raise MatchException(trace)
                T = pat.var_T.subst(inst.tyinst)
                match(pat, Abs(pat.var_name, T, t(Bound(0))))
        elif pat.is_bound():
            raise MatchException(trace)
        else:
            raise TypeError

        trace.pop()

    def restore(snapshot):
        inst.clear()
        inst.update(snapshot)
        inst.tyinst = copy(snapshot.tyinst)
        inst.var_inst = copy(snapshot.var_inst)
        inst.abs_name_inst = copy(snapshot.abs_name_inst)

    def try_context(pat, t):
        """Match `?C x_1 .. (?A x_1 ..) ..` by abstracting a subterm.

        The ordinary matcher cannot solve the context variable in a
        higher-order pattern such as `?C x (?A x)`: it would have to
        synthesize a lambda for `?C` from an occurrence of `?A x` inside
        the target.  When all but one argument of the head variable are
        already bound variables, try each proper subterm as the complex
        argument -- a term, or itself a lambda when the pattern has a
        nested binder -- abstract it as a fresh variable, and build `?C`
        from the resulting term.
        """
        if len(pat.args) < 2:
            return False
        complex_idx = None
        for i, arg in enumerate(pat.args):
            if arg in bd_vars:
                continue
            if complex_idx is not None:
                return False
            complex_idx = i
        if complex_idx is None:
            return False
        complex_pat = pat.args[complex_idx]
        if not (complex_pat.is_comb() or complex_pat.is_abs()):
            return False
        for s in subterms(t, include_root=False):
            if s.is_open():
                continue
            snapshot = copy(inst)
            try:
                match(complex_pat, s)
            except MatchException:
                restore(snapshot)
                continue
            zname = name.get_variant_name(
                'z', [v.name for v in t.get_vars()])
            z = Var(zname, s.get_type())
            t2 = replace_subterm(t, s, z)
            if t2 == t:
                restore(snapshot)
                continue
            formal = [z if i == complex_idx else arg
                      for i, arg in enumerate(pat.args)]
            try:
                C = Lambda(*(formal + [t2]))
                pat.head.T.match_incr(C.get_type(), inst.tyinst)
            except (TermException, TypeMatchException):
                restore(snapshot)
                continue
            inst[pat.head.name] = C
            return True
        return False

    match(pat, t)
    return inst

def can_first_order_match(pat, t, inst=None):
    """Return whether pat can be matched to t.

    inst : optional Inst
        Existing instantiation. Default to empty instantiation.

    """
    try:
        first_order_match(pat, t, inst)
        return True
    except MatchException:
        return False

def first_order_match_list(pats, ts, inst=None):
    """First-order matching of a list of pattern-term pairs.

    inst : optinal Inst
        Existing instantiation. Default to empty instantiation.

    """
    if inst is None:
        inst = Inst()
    else:
        inst = copy(inst)
    for pat, t in zip(pats, ts):
        _check_match_args(pat, t, inst)
    return _first_order_match_list(pats, ts, inst)


def _first_order_match_list(pats, ts, inst):
    """Matching into an Inst owned by the caller (no copy, no type gate)."""
    if len(pats) == 0:
        return inst

    if len(pats) == 1:
        return _first_order_match(pats[0], ts[0], inst)

    if is_pattern(pats[0], list(inst.keys())):
        inst = _first_order_match(pats[0], ts[0], inst)
        inst = _first_order_match_list(pats[1:], ts[1:], inst)
        return inst
    else:
        inst = _first_order_match_list(pats[1:], ts[1:], inst)
        inst = _first_order_match(pats[0], ts[0], inst)
        return inst

def is_fo_pattern(t: Term):
    """Test whether t is a first-order pattern, that is no schematic variables
    appear in function position.
    
    """

    if t.is_abs():
        return is_fo_pattern(t.body)
    elif t.is_comb():
        if t.head.is_svar():
            return False
        return all(is_fo_pattern(arg) for arg in t.args)
    else:
        return True
