# Author: Wenfan Zhou, Bohua Zhan

"""API for program verification."""

import json, os
from flask import request
from flask.json import jsonify

from core import basic
from imperative import imp_compile as imp_compiler
from backend.app import app


def _programs_dir():
    """Directory containing .imp files."""
    return basic.program_dir()



@app.route('/api/imp-list', methods=['POST'])
def imp_list():
    """List all .imp program files.

    Returns:
    * files: list of {name, text}.

    """
    programs_dir = _programs_dir()
    files = []
    for fn in sorted(os.listdir(programs_dir)):
        if fn.endswith('.imp'):
            with open(os.path.join(programs_dir, fn), 'r', encoding='utf-8') as f:
                files.append({'name': fn[:-4], 'text': f.read()})
    return jsonify({'files': files})


@app.route('/api/imp-load', methods=['POST'])
def imp_load():
    """Load an .imp file as structured data.

    Returns:
    * theory, imports, programs: [{name, vars, pre, post, body}]
    * has_pyhol, vcs: existing VCs/statuses if companion .pyhol exists

    """
    data = json.loads(request.get_data().decode("utf-8"))
    name = data['name']
    path = os.path.join(_programs_dir(), name + '.imp')
    if not os.path.exists(path):
        return jsonify({'ok': False, 'error': 'File not found: %s.imp' % name})
    try:
        with open(path, 'r', encoding='utf-8') as f:
            text = f.read()
        imp_file = imp_compiler.parse_imp(text)
        programs = []
        for prog in imp_file.programs:
            programs.append({
                'name': prog.name,
                'vars': [[nm, ty] for nm, ty in prog.vars],
                'pre': prog.pre or '',
                'post': prog.post or '',
                'body': prog.body or '',
            })

        pyhol_path = os.path.join(_programs_dir(), name + '.pyhol')
        has_pyhol = os.path.exists(pyhol_path)
        existing_vcs = []
        program_statuses = {}
        if has_pyhol:
            from syntax import pyhol as pyhol_mod
            with open(pyhol_path, 'r', encoding='utf-8') as f:
                py_data = pyhol_mod.parse_pyhol(f.read())
            status_cache = basic.load_status_data(name).get('theorems', {})
            prog_names = {p['name'] for p in programs}
            for item in py_data.get('content', []):
                if item.get('ty') != 'thm':
                    continue
                tname = item.get('name', '')
                if tname in prog_names:
                    st = basic.statuses.get(tname) or status_cache.get(tname)
                    if st:
                        program_statuses[tname] = st
                    continue
                if '_vc_' in tname:
                    prog_name, idx_str = tname.rsplit('_vc_', 1)
                    try:
                        idx = int(idx_str)
                    except ValueError:
                        continue
                    steps = item.get('steps') or []
                    smt_ok = (len(steps) == 1 and steps[0].get('method_name') == 'z3')
                    has_real = any(s.get('method_name') not in (None, 'sorry') for s in steps)
                    cached_st = basic.statuses.get(tname) or status_cache.get(tname)
                    proved = (cached_st == 'VALID') if cached_st is not None else (smt_ok or has_real)
                    prop = item.get('prop', '')
                    if isinstance(prop, list):
                        prop = ' '.join(str(x) for x in prop)
                    existing_vcs.append({
                        'program': prog_name,
                        'index': idx,
                        'name': tname,
                        'prop': prop,
                        'smt': smt_ok,
                        'proved': proved,
                        'status': cached_st or ('UNPROVED' if not has_real else 'PENDING'),
                    })

        return jsonify({
            'ok': True,
            'theory': imp_file.theory or name,
            'imports': imp_file.imports,
            'programs': programs,
            'has_pyhol': has_pyhol,
            'vcs': existing_vcs,
            'program_statuses': program_statuses,
        })
    except Exception as e:
        return jsonify({'ok': False, 'error': '%s: %s' % (e.__class__.__name__, str(e))})


@app.route('/api/imp-save', methods=['POST'])
def imp_save():
    """Save an .imp file without running verification compilation."""
    data = json.loads(request.get_data().decode("utf-8"))
    name = str(data.get('name', '')).strip()
    if not name:
        return jsonify({'ok': False, 'error': 'Program file name is required'})
    if 'programs' in data:
        text = _imp_to_text(data.get('theory', name), data.get('imports', ['hoare']), data['programs'])
    else:
        text = data.get('text') if data.get('text') is not None else data.get('code')
    if text is None:
        return jsonify({'ok': False, 'error': 'No program content provided'})
    path = os.path.join(_programs_dir(), name + '.imp')
    try:
        imp_compiler.parse_imp(text)
        with open(path, 'w', encoding='utf-8') as f:
            f.write(text)
    except Exception as e:
        return jsonify({'ok': False, 'error': '%s: %s' % (e.__class__.__name__, str(e))})
    return jsonify({'ok': True, 'name': name})


def _imp_to_text(theory, imports, programs):
    """Reconstruct .imp text from structured data."""
    lines = ['theory %s' % theory]
    if imports:
        lines.append('imports %s' % ', '.join(imports))
    lines.append('')
    for prog in programs:
        lines.append('program %s' % prog['name'])
        if prog.get('vars'):
            lines.append('  vars: %s' % ', '.join('%s: %s' % (v[0], v[1]) for v in prog['vars']))
        lines.append('  pre: %s' % prog.get('pre', 'true'))
        lines.append('  post: %s' % prog.get('post', 'true'))
        lines.append('  body:')
        for body_line in prog.get('body', '').split('\n'):
            if body_line.strip():
                lines.append('    ' + body_line.strip())
        lines.append('')
    return '\n'.join(lines)


@app.route('/api/imp-compile', methods=['POST'])
def imp_compile():
    """Save (optionally) and compile an .imp program.

    Input:
    * name: name of the program.
    * text: (optional) updated .imp text to save.

    Compiles to imperative/programs/<name>.pyhol (never library/),
    returns the verification conditions (from the kernel vcg)
    together with their z3 verdict.

    Returns:
    * ok: whether the compilation succeeded.
    * error: error message (if not ok).
    * name, num_vcs, vcs: list of {index, prop, smt} on success.

    """
    data = json.loads(request.get_data().decode("utf-8"))
    name = data['name']

    # Accept either raw text or structured programs.
    if 'programs' in data:
        text = _imp_to_text(data.get('theory', name), data.get('imports', ['hoare']), data['programs'])
    else:
        text = data.get('text')

    path = os.path.join(_programs_dir(), name + '.imp')
    try:
        if text is not None:
            with open(path, 'w', encoding='utf-8') as f:
                f.write(text)

        # Read existing .pyhol to preserve manual proofs.
        pyhol_path = os.path.join(_programs_dir(), name + '.pyhol')
        existing_pyhol = None
        if os.path.exists(pyhol_path):
            with open(pyhol_path, 'r', encoding='utf-8') as f:
                existing_pyhol = f.read()

        pyhol, num_vcs, vcs = imp_compiler.compile_file(path, existing_pyhol_text=existing_pyhol)

        # Write the translated theorem file.
        with open(pyhol_path, 'w', encoding='utf-8') as f:
            f.write(pyhol)

        # Refresh metadata so that the generated file is visible to
        # load-json-file / validate-theory immediately, without
        # polluting the main IDE's library file list.
        basic.load_metadata()
        basic.theory_cache.pop(name, None)
        basic.inject_program_metadata(name)
    except Exception as e:
        return jsonify({'ok': False, 'error': '%s: %s' % (e.__class__.__name__, str(e))})

    return jsonify({'ok': True, 'name': name, 'num_vcs': num_vcs, 'vcs': vcs})
