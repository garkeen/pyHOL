"""Utilities for first-order logic.

References:
Chapter 3, Handbook of Practical Logic and Automated Reasoning.
"""

from kernel.type import TFun
from kernel import term
from kernel.term import Var, Abs, Forall
from syntax.logicops import And, Or, Not, false, true, exists, is_not, is_conj, is_disj, is_exists
from util import name

def has_bound0(fm):
    """Determine whether the bound variable of the given abstraction
    appears in the body.

    """
    def rec(t, n):
        if t.is_var() or t.is_const():
            return False
        elif t.is_comb():
            return rec(t.fun, n) or rec(t.arg, n)
        elif t.is_abs():
            return rec(t.body, n+1)
        elif t.is_bound():
            return t.n == n
        else:
            raise TypeError
    return rec(fm, 0)

def simplify1(fm):
    """Simplify formula for one step."""
    if is_not(fm):
        if fm.arg == false:
            return true
        elif fm.arg == true:
            return false
        elif is_not(fm.arg):
            return fm.arg.arg
        else:
            return fm
    elif is_conj(fm):
        if fm.arg1 == false or fm.arg == false:
            return false
        elif fm.arg1 == true:
            return fm.arg
        elif fm.arg == true:
            return fm.arg1
        else:
            return fm
    elif is_disj(fm):
        if fm.arg1 == true or fm.arg == true:
            return true
        elif fm.arg1 == false:
            return fm.arg
        elif fm.arg == false:
            return fm.arg1
        else:
            return fm
    elif fm.is_implies():
        if fm.arg1 == false or fm.arg == true:
            return true
        elif fm.arg1 == true:
            return fm.arg
        elif fm.arg == false:
            return Not(fm.arg1)
        else:
            return fm
    elif fm.is_equals():
        if fm.arg1 == true:
            return fm.arg
        elif fm.arg == true:
            return fm.arg1
        elif fm.arg1 == false:
            return Not(fm.arg)
        elif fm.arg == false:
            return Not(fm.arg1)
        else:
            return fm
    elif fm.is_forall() or is_exists(fm):
        if has_bound0(fm.arg.body):
            return fm
        else:
            return fm.arg.subst_bound(Var("_u", fm.arg.var_T))
    else:
        return fm

def simplify(fm):
    """Simplify formula.
    
    Remove true, false, and vacuous forall/exists quantification.

    """
    if is_not(fm):
        return simplify1(Not(simplify(fm.arg)))
    elif is_conj(fm) or is_disj(fm) or fm.is_implies() or fm.is_equals():
        return simplify1(fm.head(simplify(fm.arg1), simplify(fm.arg)))
    elif fm.is_forall() or is_exists(fm):
        if not fm.arg.is_abs():
            raise AssertionError("simplify: expected fm.arg to be an abstraction, got %r" % (fm.arg,))
        return simplify1(fm.fun(Abs(fm.arg.var_name, fm.arg.var_T, simplify(fm.arg.body))))
    else:
        return fm

def nnf(fm):
    """Negation normal form of a formula."""
    if is_conj(fm):
        return And(nnf(fm.arg1), nnf(fm.arg))
    elif is_disj(fm):
        return Or(nnf(fm.arg1), nnf(fm.arg))
    elif fm.is_implies():
        return Or(nnf(Not(fm.arg1)), nnf(fm.arg))
    elif fm.is_equals():
        return Or(And(nnf(fm.arg1), nnf(fm.arg)),
                  And(nnf(Not(fm.arg1)), nnf(Not(fm.arg))))
    elif is_not(fm):
        p = fm.arg
        if is_not(p):
            return nnf(p.arg)
        elif is_conj(p):
            return Or(nnf(Not(p.arg1)), nnf(Not(p.arg)))
        elif is_disj(p):
            return And(nnf(Not(p.arg1)), nnf(Not(p.arg)))
        elif p.is_implies():
            return And(nnf(p.arg1), nnf(Not(p.arg)))
        elif p.is_equals():
            return Or(And(nnf(p.arg1), nnf(Not(p.arg))),
                      And(nnf(Not(p.arg1)), nnf(p.arg)))
        elif p.is_forall():
            if not p.arg.is_abs():
                raise AssertionError("nnf: expected p.arg to be an abstraction, got %r" % (p.arg,))
            return exists(p.arg.var_T)(Abs(p.arg.var_name, p.arg.var_T, nnf(Not(p.arg.body))))
        elif is_exists(p):
            if not p.arg.is_abs():
                raise AssertionError("nnf: expected p.arg to be an abstraction, got %r" % (p.arg,))
            return term.forall(p.arg.var_T)(Abs(p.arg.var_name, p.arg.var_T, nnf(Not(p.arg.body))))
        else:
            return fm
    elif fm.is_forall() or is_exists(fm):
        if not fm.arg.is_abs():
            raise AssertionError("nnf: expected fm.arg to be an abstraction, got %r" % (fm.arg,))
        return fm.fun(Abs(fm.arg.var_name, fm.arg.var_T, nnf(fm.arg.body)))
    else:
        return fm

def skolem(fm):
    """Skolemize the formula. Assume the formula is already in nnf."""
    var_names = [v.name for v in fm.get_vars()]

    def rec(t,bd_var:list):
        if is_exists(t):
            # Obtain the list of variables that t depends on, not
            # counting functions (including skolem functions).
            xs1 = [v for v in t.arg.body.get_vars() if not v.T.is_fun() and v in bd_var]
            xs2 = [v for v in t.arg.body.get_vars() if not v.T.is_fun() and v not in bd_var]
            xs = xs1 + xs2
            # Obtain the new skolem variable.
            nm = "c_" + t.arg.var_name if len(xs) == 0 else "f_" + t.arg.var_name
            nm = name.get_variant_name(nm, var_names)
            var_names.append(nm)
            # Obtain the concrete instantiation of the skolem variable.
            T = TFun(*([x.T for x in xs] + [t.arg.var_T]))
            f = Var(nm, T)(*xs)
            return rec(t.arg.subst_bound(f),bd_var.copy())
        elif t.is_forall():
            nm = name.get_variant_name(t.arg.var_name, var_names)
            var_names.append(nm)
            v = Var(nm, t.arg.var_T)
            body = t.arg.subst_bound(v)
            bd_var.append(v)
            return Forall(v, rec(body, bd_var.copy()))
        elif is_conj(t) or is_disj(t):
            t1 = rec(t.arg1,bd_var.copy())
            t2 = rec(t.arg,bd_var.copy())
            return t.head(t1, t2)
        else:
            return t

    return rec(fm,[])

def askolemize(fm):
    """Perform simplify, nnf, and skolem transformations."""
    simp_fm = nnf(simplify(fm))
    return skolem(simp_fm)
