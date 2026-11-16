# Author: Bohua Zhan

"""Basic data structure for commands.

These are Python-level AST nodes produced by parser2.  The Translator
in imp_compile.py converts them into HOL com terms; VCG itself operates
on HOL terms (imp.py), not on these objects.
"""

from imperative import expr


class Com():
    """Base class for commands.

    Five core constructors (Skip, Assign, Seq, Cond, While) plus
    For, Break, Continue as syntax sugar.  Each subclass stores the
    structural fields accessed by imp_compile.Translator.
    """


class Skip(Com):
    """Skip program."""
    pass

class Assign(Com):
    """Assign program."""
    def __init__(self, v, e):
        if isinstance(v, str):
            v = expr.Var(v)
        if not (isinstance(v, expr.Expr) and v.is_ident and isinstance(e, expr.Expr)):
            raise AssertionError("Assign: expect an identifier expression and an expression, got %r and %r" % (v, e))
        self.v = v
        self.e = e

class Seq(Com):
    """Sequence program."""
    def __init__(self, c1, c2):
        if not (isinstance(c1, Com) and isinstance(c2, Com)):
            raise AssertionError("Seq: expect two Com arguments, got %r and %r" % (c1, c2))
        self.c1 = c1
        self.c2 = c2

class Cond(Com):
    """Conditional program."""
    def __init__(self, b, c1, c2):
        if not (isinstance(b, expr.Expr) and isinstance(c1, Com) and isinstance(c2, Com)):
            raise AssertionError("Cond: expect an expression and two Com arguments, got %r, %r and %r" % (b, c1, c2))
        self.b = b
        self.c1 = c1
        self.c2 = c2

class While(Com):
    """While program."""
    def __init__(self, b, inv, c):
        if not (isinstance(b, expr.Expr) and isinstance(inv, expr.Expr) and isinstance(c, Com)):
            raise AssertionError("While: expect two expressions and a Com argument, got %r, %r and %r" % (b, inv, c))
        self.b = b
        self.inv = inv
        self.c = c

class For(Com):
    """For program: for (init; cond; step) { [inv] body }.

    Desugared by the compiler into a flag variable plus a While.
    """
    def __init__(self, init, cond, step, inv, c):
        if not (isinstance(init, Com) and isinstance(cond, expr.Expr)):
            raise AssertionError("For: expect init to be a Com and cond to be an expression, got %r and %r" % (init, cond))
        if not (isinstance(step, Com) and isinstance(inv, expr.Expr) and isinstance(c, Com)):
            raise AssertionError("For: expect step to be a Com, inv to be an expression and c to be a Com, got %r, %r and %r" % (step, inv, c))
        self.init = init
        self.cond = cond
        self.step = step
        self.inv = inv
        self.c = c

class Break(Com):
    """Break program: exit the innermost loop."""
    pass

class Continue(Com):
    """Continue program: jump to the next loop iteration."""
    pass

class Assert(Com):
    """Assertion checkpoint (desugared by Translator)."""
    def __init__(self, cond):
        if not isinstance(cond, expr.Expr):
            raise AssertionError("Assert: expect an expression, got %r" % (cond,))
        self.cond = cond

class ArrayAssign(Com):
    """Array element assignment: a[i] := e (desugared by Translator)."""
    def __init__(self, name, idx, e):
        if not isinstance(name, str):
            raise AssertionError("ArrayAssign: expect a string name, got %r" % (name,))
        self.name = name
        self.idx = idx
        self.e = e

class DerefAssign(Com):
    """Memory write: !p := e."""
    def __init__(self, ptr, e):
        if not (isinstance(ptr, expr.Expr) and isinstance(e, expr.Expr)):
            raise AssertionError("DerefAssign: expect two expressions, got %r and %r" % (ptr, e))
        self.ptr = ptr
        self.e = e

class New(Com):
    """Allocate: p := new, taking the address lim and incrementing lim."""
    def __init__(self, v):
        self.v = str(v)

class Call(Com):
    """Function call (desugared by Translator using callee spec)."""
    def __init__(self, result, fname, args):
        self.result = result
        self.fname = fname
        self.args = list(args)
