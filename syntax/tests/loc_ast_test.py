"""Tests for syntax.loc_ast and core.conv loc_conv / subterm_at alignment."""

import pytest

from core import context
from core.conv import loc_conv, subterm_at, all_conv
from kernel import theory
from syntax import loc_ast, settings


def _walk_locs(node):
    if isinstance(node, dict) and 'loc' in node and 'raw' not in node:
        yield node
        for part in node.get('parts') or []:
            if isinstance(part, dict) and 'raw' not in part:
                yield from _walk_locs(part)


def test_loc_ast_every_node_resolves_with_subterm_at():
    with theory.fresh_theory():
        context.set_context(
            'logic',
            vars={
                'A': 'bool', 'B': 'bool', 'C': 'bool',
                'P': "'a => bool", 'Q': "'a => bool",
                'x': "'a", 'y': "'a",
            },
        )
        props = [
            'A & B --> C',
            '~A | (B & C)',
            '!x. P x --> Q x & A',
            'if A then x else y',
            '(%z. P z) x',
        ]
        with settings.global_setting(unicode=True):
            for prop_str in props:
                t = context.parse_term(prop_str)
                res = loc_ast.term_to_loc_ast(t)
                assert res['truncated'] is False
                assert res['node_count'] >= 1
                locs = [n['loc'] for n in _walk_locs(res['ast'])]
                assert locs[0] == ''
                for loc in locs:
                    sub = subterm_at(t, loc)
                    assert sub is not None
                    # Verify loc_conv accepts the exact same path cleanly.
                    assert loc_conv(loc, all_conv()).eval(t).prop.rhs == t


def test_loc_ast_truncates_at_max_nodes():
    with theory.fresh_theory():
        context.set_context('logic', vars={'A': 'bool', 'B': 'bool', 'C': 'bool'})
        t = context.parse_term('(A & B) --> (B & C) --> (A & C)')
        res = loc_ast.term_to_loc_ast(t, max_nodes=4)
        assert res['truncated'] is True
        assert res['node_count'] == 4


def test_subterm_at_and_loc_conv_invalid_inputs():
    with theory.fresh_theory():
        context.set_context('logic', vars={'A': 'bool', 'B': 'bool'})
        atom = context.parse_term('A')
        with pytest.raises(AssertionError):
            subterm_at(atom, '2')
        with pytest.raises(AssertionError):
            subterm_at(atom, '0')
        with pytest.raises(AssertionError):
            subterm_at(atom, 'b')
        with pytest.raises(AssertionError):
            loc_conv('9', all_conv())
