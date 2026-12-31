"""Build a location-annotated term AST mirroring pretty-printer syntax.

Every compound node carries its exact HOL ``loc`` path compatible with
``core.conv.loc_conv`` / ``core.conv.subterm_at``:
- ``""``: root term
- ``"0"``: function part of ``Comb(f, a)``
- ``"1"``: argument part of ``Comb(f, a)``
- ``"b"``: body of ``Abs(x, body)``

This module lives in ``syntax/`` and must not import layers above it.
"""

from copy import copy

from kernel import term
from syntax import infertype, operator, pprint
from syntax.settings import settings
from syntax import list_tools as list_mod
from syntax import set_tools as set_mod
from syntax import string_tools as string_mod
from util import name as name_util


def _join(prefix: str, step: str) -> str:
    return step if not prefix else prefix + '.' + step


def _is_if(t) -> bool:
    return t.is_comb("IF", 3)


def _node_text(parts) -> str:
    out = []
    for p in parts:
        if isinstance(p, dict) and 'raw' in p:
            out.append(p['raw'])
        else:
            out.append(p['text'])
    return ''.join(out)


def _wrap_brackets(node: dict) -> dict:
    return {
        'loc': node['loc'],
        'text': '(' + node['text'] + ')',
        'kind': node['kind'],
        'parts': [{'raw': '('}, node, {'raw': ')'}],
    }


def _priority_pair(t):
    if ((t.is_number() and isinstance(t.dest_number(), int) and t.dest_number() >= 0)
            or list_mod.is_literal_list(t)):
        return 100, pprint.ATOM
    if t.is_comb():
        op_data = operator.get_info_for_fun(t.head)
        binder_data = operator.get_binder_info_for_fun(t.head)
        if op_data is not None:
            return op_data.priority, (pprint.UNARY if op_data.arity == operator.UNARY else pprint.BINARY)
        if binder_data is not None or _is_if(t):
            return 10, pprint.BINDER
        return 95, pprint.FUN_APPL
    if t.is_abs():
        return 10, pprint.BINDER
    return 100, pprint.ATOM


def _priority(t):
    return _priority_pair(t)[0]


def _plain_fallback(t, bd_vars) -> str:
    if t.is_bound():
        return bd_vars[t.n] if t.n < len(bd_vars) else f'#{t.n}'
    if t.is_var() or t.is_svar() or t.is_const():
        return t.name
    try:
        return pprint.print_ast(pprint.get_ast_term(t))
    except Exception:
        return str(t)


def _mk_leaf(loc: str, text: str, kind: str = 'atom', *, truncated: bool = False) -> dict:
    d = {'loc': loc, 'text': text, 'kind': kind}
    if truncated:
        d['truncated'] = True
    return d


def term_to_loc_ast(t: term.Term, *, max_nodes: int = 1200) -> dict:
    """Return ``{'ast': dict, 'node_count': int, 'truncated': bool}`` for ``t``.

    Generated strictly on demand (for one selected goal or fact). Caps total
    emitted nodes at ``max_nodes`` so pathological terms degrade gracefully.
    """
    copy_t = copy(t)
    infertype.infer_printed_type(copy_t)
    var_names = [v.name for v in copy_t.get_vars()]
    count = 0
    truncated = False

    def wrap_display_bracket(node: dict, need_bracket: bool) -> dict:
        if not need_bracket:
            return node
        # Keep the node's own loc on the outer wrapper so clicking '(' or ')'
        # selects the same term while keeping a clean inner structure.
        return {
            'loc': node['loc'],
            'text': '(' + node['text'] + ')',
            'kind': node['kind'],
            'parts': [{'raw': '('}, {'raw': node['text'], 'hit': True} if 'parts' not in node else node, {'raw': ')'}],
        }

    def build(cur, loc: str, bd_vars):
        nonlocal count, truncated
        count += 1
        if count > max_nodes:
            truncated = True
            return _mk_leaf(loc, _plain_fallback(cur, bd_vars), 'atom', truncated=True)

        # Numeric literals
        if (cur.is_zero() or cur.is_one()
                or (cur.is_comb('of_nat', 1) and cur.arg.is_binary() and cur.arg.dest_binary() >= 2)):
            return _mk_leaf(loc, str(cur.dest_number()), 'atom')

        # List literals: cons h (cons h2 nil)
        if list_mod.is_literal_list(cur):
            if cur.is_const():
                return _mk_leaf(loc, '[]', 'list')
            parts = [{'raw': '[', 'hit': True}]
            walk = cur
            walk_loc = loc
            first = True
            while walk.is_comb('cons', 2):
                if not first:
                    parts.append({'raw': ', ', 'hit': True})
                first = False
                parts.append(build(walk.arg1, _join(walk_loc, '0.1'), bd_vars))
                walk = walk.arg
                walk_loc = _join(walk_loc, '1')
            parts.append({'raw': ']', 'hit': True})
            return {'loc': loc, 'text': _node_text(parts), 'kind': 'list', 'parts': parts}

        # Set literals: insert x (insert y empty_set)
        if set_mod.is_literal_set(cur):
            if set_mod.is_empty_set(cur):
                return _mk_leaf(loc, '∅' if settings.unicode else '{}', 'set')
            if cur.is_comb('insert', 2):
                parts = [{'raw': '{', 'hit': True}]
                walk = cur
                walk_loc = loc
                first = True
                while walk.is_comb('insert', 2):
                    if not first:
                        parts.append({'raw': ', ', 'hit': True})
                    first = False
                    parts.append(build(walk.arg1, _join(walk_loc, '0.1'), bd_vars))
                    walk = walk.arg
                    walk_loc = _join(walk_loc, '1')
                parts.append({'raw': '}', 'hit': True})
                return {'loc': loc, 'text': _node_text(parts), 'kind': 'set', 'parts': parts}

        # Char / String literals
        if string_mod.is_char(cur):
            return _mk_leaf(loc, "'" + string_mod.dest_char(cur) + "'", 'atom')
        if string_mod.is_string(cur):
            return _mk_leaf(loc, '"' + string_mod.dest_string(cur) + '"', 'atom')

        # Natural interval
        if cur.is_comb('nat_interval', 2):
            p0 = build(cur.arg1, _join(loc, '0.1'), bd_vars)
            p1 = build(cur.arg, _join(loc, '1'), bd_vars)
            parts = [{'raw': '{', 'hit': True}, p0, {'raw': '..', 'hit': True}, p1, {'raw': '}', 'hit': True}]
            return {'loc': loc, 'text': _node_text(parts), 'kind': 'interval', 'parts': parts}

        # Set comprehension: collect (%x. body)
        if cur.is_comb('collect', 1) and cur.arg.is_abs():
            nm = name_util.get_variant_name(cur.arg.var_name, var_names)
            var_names.append(nm)
            body = build(cur.arg.body, _join(loc, '1.b'), [nm] + bd_vars)
            var_names.remove(nm)
            parts = [{'raw': '{' + nm + '. ', 'hit': True}, body, {'raw': '}', 'hit': True}]
            return {'loc': loc, 'text': _node_text(parts), 'kind': 'collect', 'parts': parts}

        # IF P then x else y
        if _is_if(cur):
            p_node = build(cur.args[0], _join(loc, '0.0.1'), bd_vars)
            x_node = build(cur.args[1], _join(loc, '0.1'), bd_vars)
            y_node = build(cur.args[2], _join(loc, '1'), bd_vars)
            parts = [
                {'raw': 'if ', 'hit': True}, p_node,
                {'raw': ' then ', 'hit': True}, x_node,
                {'raw': ' else ', 'hit': True}, y_node,
            ]
            return {'loc': loc, 'text': _node_text(parts), 'kind': 'ite', 'parts': parts}

        if cur.is_svar():
            return _mk_leaf(loc, '?' + cur.name, 'atom')
        if cur.is_var() or cur.is_const():
            return _mk_leaf(loc, cur.name, 'atom')
        if cur.is_bound():
            nm = bd_vars[cur.n] if cur.n < len(bd_vars) else f'#{cur.n}'
            return _mk_leaf(loc, nm, 'atom')

        if cur.is_comb():
            op_data = operator.get_info_for_fun(cur.head)
            binder_data = operator.get_binder_info_for_fun(cur.head)

            # Binary infix operator: Comb(Comb(op, arg1), arg2)
            if op_data and op_data.arity == operator.BINARY and cur.is_binop():
                arg1, arg2 = cur.args
                n1 = build(arg1, _join(loc, '0.1'), bd_vars)
                if ((op_data.assoc == operator.LEFT and _priority(arg1) < op_data.priority)
                        or (op_data.assoc == operator.RIGHT and _priority(arg1) <= op_data.priority)):
                    n1 = wrap_display_bracket(n1, True)

                op_str = op_data.unicode_op if settings.unicode else op_data.ascii_op
                n2 = build(arg2, _join(loc, '1'), bd_vars)
                if (op_data.fun_name == 'append'
                        and arg2.is_comb('cons', 2)
                        and not list_mod.is_literal_list(arg2)):
                    n2 = wrap_display_bracket(n2, True)
                elif ((op_data.assoc == operator.LEFT and _priority(arg2) <= op_data.priority)
                      or (op_data.assoc == operator.RIGHT and _priority(arg2) < op_data.priority)):
                    n2 = wrap_display_bracket(n2, True)

                parts = [n1, {'raw': ' ' + op_str + ' ', 'hit': True}, n2]
                return {'loc': loc, 'text': _node_text(parts), 'kind': 'binary', 'parts': parts}

            # Unary prefix operator: Comb(op, arg)
            if op_data and op_data.arity == operator.UNARY:
                op_str = op_data.unicode_op if settings.unicode else op_data.ascii_op
                n_arg = build(cur.arg, _join(loc, '1'), bd_vars)
                arg_prior, arg_type = _priority_pair(cur.arg)
                if arg_prior < op_data.priority or arg_type == pprint.FUN_APPL:
                    n_arg = wrap_display_bracket(n_arg, True)
                parts = [{'raw': op_str, 'hit': True}, n_arg]
                return {'loc': loc, 'text': _node_text(parts), 'kind': 'unary', 'parts': parts}

            # Binder application: Comb(B, Abs(x, body))
            if binder_data and cur.arg.is_abs():
                binder_str = binder_data.unicode_op if settings.unicode else binder_data.ascii_op
                nm = name_util.get_variant_name(cur.arg.var_name, var_names)
                var_names.append(nm)
                body = build(cur.arg.body, _join(loc, '1.b'), [nm] + bd_vars)
                var_names.remove(nm)
                parts = [{'raw': binder_str + nm + '. ', 'hit': True}, body]
                return {'loc': loc, 'text': _node_text(parts), 'kind': 'binder', 'parts': parts}

            # General application: Comb(fun, arg)
            n_fun = build(cur.fun, _join(loc, '0'), bd_vars)
            fun_prior, fun_type = _priority_pair(cur.fun)
            if fun_prior < 95 or fun_type == pprint.UNARY:
                n_fun = wrap_display_bracket(n_fun, True)
            n_arg = build(cur.arg, _join(loc, '1'), bd_vars)
            if _priority(cur.arg) <= 95:
                n_arg = wrap_display_bracket(n_arg, True)
            parts = [n_fun, {'raw': ' ', 'hit': True}, n_arg]
            return {'loc': loc, 'text': _node_text(parts), 'kind': 'app', 'parts': parts}

        if cur.is_abs():
            op_str = 'λ' if settings.unicode else '%'
            nm = name_util.get_variant_name(cur.var_name, var_names)
            var_names.append(nm)
            body = build(cur.body, _join(loc, 'b'), [nm] + bd_vars)
            var_names.remove(nm)
            parts = [{'raw': op_str + nm + '. ', 'hit': True}, body]
            return {'loc': loc, 'text': _node_text(parts), 'kind': 'binder', 'parts': parts}

        return _mk_leaf(loc, _plain_fallback(cur, bd_vars), 'atom')

    ast = build(copy_t, '', [])
    return {
        'ast': ast,
        'node_count': min(count, max_nodes),
        'truncated': truncated,
    }
