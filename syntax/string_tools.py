# Author: Bohua Zhan

from kernel.type import TFun, TConst
from syntax.numeral import NatType
from kernel.term import Term, Const
from syntax.numeral import Binary
from syntax.list_tools import ListType, mk_literal_list, is_literal_list, dest_literal_list

"""Utility functions for characters and strings."""

charT = TConst("char")
stringT = TConst("string")

Char = Const("Char", TFun(NatType, charT))
String = Const("String", TFun(ListType(charT), stringT))

def mk_char(c):
    """Given a Python string of length 1, return the corresponding
    HOL character.

    """
    if not (isinstance(c, str) and len(c) == 1):
        raise AssertionError("mk_char: expect a string of length 1, got %r" % (c,))
    return Char(Binary(ord(c)))

def mk_string(s):
    """Given a Python string, return the corresponding HOL string."""
    if not isinstance(s, str):
        raise AssertionError("mk_string: expect a string, got %r" % (s,))
    return String(mk_literal_list([mk_char(c) for c in s], charT))

def is_char(t):
    """Whether the given term is a HOL character."""
    if not isinstance(t, Term):
        raise AssertionError("is_char: expect a Term, got %r" % (t,))
    return t.is_comb('Char', 1) and t.arg.is_binary()

def is_string(t):
    """Whether the given term is a HOL string."""
    if not isinstance(t, Term):
        raise AssertionError("is_string: expect a Term, got %r" % (t,))
    return t.is_comb('String', 1) and is_literal_list(t.arg) and \
        all(is_char(c) for c in dest_literal_list(t.arg))

def dest_char(t):
    """Given a HOL character, return the corresponding Python string
    of length 1.

    """
    if not isinstance(t, Term):
        raise AssertionError("dest_char: expect a Term, got %r" % (t,))
    if not (t.is_comb('Char', 1) and t.arg.is_binary()):
        raise AssertionError("dest_char: expect a Char application to a binary, got %r" % (t,))
    return chr(t.arg.dest_binary())

def dest_string(t):
    """Given a HOL string, return the corresponding Python string."""
    if not isinstance(t, Term):
        raise AssertionError("dest_string: expect a Term, got %r" % (t,))
    if not (t.is_comb('String', 1) and is_literal_list(t.arg)):
        raise AssertionError("dest_string: expect a String application to a literal list, got %r" % (t,))
    return ''.join(dest_char(c) for c in dest_literal_list(t.arg))
