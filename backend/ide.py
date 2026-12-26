# Author: Chaozhu Xiang, Bohua Zhan

import json, os, traceback, time
import copy
from flask import request
from flask.json import jsonify
from pstats import Stats
import cProfile

from kernel import theory
from kernel.theory import TheoryException
from syntax import parser, printer, settings, pprint
from method import init as server
from method import methods as method
from kernel.proof import ItemID
from core import basic
from core import context
from core import verify
from core import items
from backend.app import app
from syntax import pyhol


def _load_theory_for_proof(theory_name, thm_name, vars):
    """Helper to set up theory context for proof operations.
    
    For new theorems not yet saved to disk, thm_name may not exist in the
    theory file. In that case, load the full theory without a limit.
    """
    if thm_name:
        try:
            context.set_context(theory_name, limit=('thm', thm_name), vars=vars)
            return
        except theory.TheoryException:
            pass  # Theorem not in file (new theorem), fall through
    context.set_context(theory_name, vars=vars)


def _create_proof_state(prop, steps, index=None):
    """Create proof state and replay steps using stable-ID pipeline."""
    from method.stable_state import StableProofState
    vars_dict = {nm: T for nm, T in context.ctxt.vars.items()}
    sps = StableProofState.create(prop, vars_dict)
    replay = steps[:index] if index is not None else steps
    history = []
    for step in replay:
        ok = sps.apply_method_dict(step)
        entry = {'goal': step.get('goal', 0), 'facts': step.get('facts', [])}
        if not ok:
            entry['error'] = {'err_type': 'ReplayError', 'err_str': 'failed at %s' % step.get('method_name', '?')}
        history.append(entry)
    return sps.state, history


def _fill_step_annotations(item):
    """Replay a theorem's steps and backfill #[N] annotations.

    Steps saved by older versions only stored new_ids (sid) but not the
    proposition text. Replaying assigns the correct sids, so we can
    regenerate [{sid, prop}] entries and export them as #[N] prop lines.

    Mutates item['steps'] in place; silently does nothing if replay fails.
    """
    from method.stable_state import StableProofState
    steps = item.get('steps') or []
    if not steps or all(s.get('new_items') for s in steps):
        return
    try:
        vars_dict = {}
        context.set_context(None, vars=item.get('vars') or {})
        vars_dict = {nm: T for nm, T in context.ctxt.vars.items()}
        sps = StableProofState.create(item.get('prop'), vars_dict)
    except Exception:
        return
    for step in steps:
        old_ths = set(sps.th2sid.keys())
        if not sps.apply_method_dict(step):
            return
        if not step.get('new_items'):
            new_items = sps._find_new_items(old_ths)
            if new_items:
                with settings.global_setting(unicode=True):
                    step['new_items'] = [{'sid': sid, 'prop': printer.print_term(th.prop)}
                                         for sid, th in new_items]


def _register_parsed_item(item):
    """Extend `theory.thy` and parser state with an already-parsed item."""
    if item.error is not None:
        return
    ext = item.get_extension()
    if ext:
        theory.thy.unchecked_extend(ext)
    if item.ty == 'type.abbrev':
        parser.add_type_abbrev(item.name, item.args, item.defn)
    elif item.ty == 'class':
        parser.add_class(item.name, *item.entries)


def _apply_derived_group(group_dicts, declared, fun_errors):
    """Apply derived items (recursively expanding nested `fun`) onto theory.thy."""
    from core import fungen
    exts_text = []
    for raw_d in group_dicts:
        if raw_d.get('ty') == 'def.ind':
            nested = fungen.expand_item(copy.deepcopy(raw_d), declared, errors=fun_errors)
            if nested is not None:
                exts_text.extend(_apply_derived_group(nested, declared, fun_errors))
                continue
        item = items.parse_item(copy.deepcopy(raw_d))
        if item.error is None:
            try:
                _register_parsed_item(item)
                ext_list = item.get_extension()
                with settings.global_setting(highlight=False, unicode=True, line_length=None):
                    txt = printer.print_extensions(ext_list)
                    if txt:
                        exts_text.append(txt)
            except TheoryException:
                pass
    return exts_text


def _prepare_theory_env(filename):
    """Load theory metadata/domains/imports up to start of `filename`."""
    basic.load_theory_cache(filename)
    basic.load_theory(filename, limit='start')


def _apply_source_step(raw_item, declared, pending_sizes, raw_content, fun_errors):
    """Apply one raw `.pyhol` source item (and its generator expansions) to `theory.thy`.

    Returns `(parsed_item, derived_ext_text, gen_error)`.
    """
    from core import fungen, datgen

    raw_copy = copy.deepcopy(raw_item)
    raw_copy.pop('_src', None)
    ty = raw_copy.get('ty')
    derived_exts = []
    gen_error = None

    if ty == 'def.ind':
        derived = fungen.expand_item(copy.deepcopy(raw_copy), declared, errors=fun_errors)
        item = items.parse_item(copy.deepcopy(raw_copy))
        if derived is not None:
            derived_exts.extend(_apply_derived_group(derived, declared, fun_errors))
        else:
            name = raw_copy.get('name') or ' and '.join(g.get('name', '') for g in raw_copy.get('groups', []))
            if name in fun_errors:
                gen_error = fun_errors[name]
            elif raw_copy.get('block_error'):
                gen_error = raw_copy['block_error']
            if item.error is None:
                try:
                    _register_parsed_item(item)
                except TheoryException:
                    pass
    else:
        item = items.parse_item(copy.deepcopy(raw_copy))
        if item.error is None:
            try:
                _register_parsed_item(item)
            except TheoryException:
                pass
        if ty == 'type.ind':
            pending_sizes.append(copy.deepcopy(raw_copy))
            try:
                derived_dt = datgen.expand_item(copy.deepcopy(raw_copy), raw_content)
                if derived_dt is not None:
                    derived_exts.extend(_apply_derived_group(derived_dt, declared, fun_errors))
            except Exception:
                pass

    # Retry pending size families as soon as SIZE_LESS_DEPS are available.
    if pending_sizes:
        try:
            ready = all(theory.get_theorem(n) for n in datgen.SIZE_LESS_DEPS)
        except Exception:
            ready = False
        if ready:
            still = []
            for dt in pending_sizes:
                try:
                    if not datgen.size_expected(dt):
                        still.append(dt)
                        continue
                    derived_sz = datgen.expand_size(copy.deepcopy(dt))
                except Exception:
                    derived_sz = None
                if derived_sz is None:
                    still.append(dt)
                else:
                    _apply_derived_group(derived_sz, declared, fun_errors)
            pending_sizes[:] = still

    return item, '\n'.join(derived_exts), gen_error


def _safe_export_web(item, line_length, derived_ext=''):
    """Export an Item to web dict with fallback on malformed items."""
    try:
        with settings.global_setting(line_length=line_length):
            output_item = item.export_web()
    except Exception:
        try:
            output_item = item.export_json()
        except Exception:
            output_item = {
                'ty': item.ty,
                'name': item.name or '',
            }
            if item.ty in ('thm', 'thm.ax'):
                output_item['vars'] = dict(item.vars) if isinstance(item.vars, dict) else {}
                output_item['prop'] = str(item.prop) if item.prop else ''
                output_item['attributes'] = getattr(item, 'attributes', [])
        output_item['display'] = {'name': item.name or '', 'ty': item.ty}
        output_item['edit'] = {'name': item.name or '', 'ty': item.ty}
    if item.error is not None and 'error' not in output_item:
        output_item['error'] = {
            'err_type': item.error.__class__.__name__,
            'err_str': str(item.error),
            'trace': getattr(item, 'trace', ''),
        }
    if derived_ext:
        existing_ext = output_item.get('ext', '')
        output_item['ext'] = (existing_ext + '\n' + derived_ext).strip() if existing_ext else derived_ext
    return output_item


@app.route('/api/item-schema', methods=['GET', 'POST'])
def item_schema():
    """Return metadata for all supported .pyhol item types and attributes."""
    return jsonify(items.get_item_schema())


@app.route('/api/find-files', methods=['POST'])
def find_files():
    """Return list of theory files and supported item schema.

    Returns:
    * theories: list of theory names.
    * item_schema: metadata for all .pyhol item types and attributes.

    """
    basic.load_metadata()

    files = []
    for name, cache in basic.theory_cache.items():
        files.append((cache['order'], name))
    files.sort()

    return jsonify({
        'theories': tuple(name for _, name in files),
        'item_schema': items.get_item_schema(),
    })


@app.route('/api/load-json-file', methods=['POST'])
def load_json_file():
    """Load editable source content of a .pyhol theory file.

    Input:
    * filename: name of the file.
    * line_length: maximum length of printed line.

    Returns:
    * name, imports, domains, description, content (source items only),
      item_schema, cached_statuses, cached_errors.

    """
    data = json.loads(request.get_data().decode("utf-8"))
    filename = data['filename']
    line_length = data.get('line_length')
    profile = data.get('profile', False)

    if profile:
        pr = cProfile.Profile()
        pr.enable()

    cache = basic.load_theory_cache(filename)
    raw_data = basic.load_pyhol_data(filename)
    raw_content = raw_data.get('content', [])
    declared = {it['name'] for it in raw_content if it.get('ty') in ('thm', 'thm.ax')}
    pending_sizes = []
    fun_errors = {}

    f_data = {
        'name': filename,
        'imports': raw_data.get('imports', cache['imports']),
        'domains': raw_data.get('domains', cache.get('domains', [])),
        'description': raw_data.get('description', cache['description']),
        'content': [],
        'item_schema': items.get_item_schema(),
    }

    with theory.fresh_theory():
        basic.load_theory(filename, limit='start')
        for raw_item in raw_content:
            item, derived_ext, gen_error = _apply_source_step(
                raw_item, declared, pending_sizes, raw_content, fun_errors)
            output_item = _safe_export_web(item, line_length, derived_ext=derived_ext)
            output_item.pop('error', None)
            if gen_error and not derived_ext and raw_item.get('ty') == 'def.ind':
                output_item['fun_error'] = gen_error
            f_data['content'].append(output_item)

    disk_cache = basic.load_status_data(filename)
    cached_statuses = dict(disk_cache.get('theorems', {}))
    cached_errors = dict(disk_cache.get('errors', {}))
    for it in f_data['content']:
        if it.get('ty') in ('thm', 'thm.ax'):
            nm = it.get('name')
            if nm in basic.statuses:
                cached_statuses[nm] = basic.statuses[nm]
                if basic.statuses[nm] == 'VALID':
                    cached_errors.pop(nm, None)
                elif nm in basic.errors and basic.errors[nm]:
                    cached_errors[nm] = basic.errors[nm]
            elif nm not in cached_statuses:
                cached_statuses[nm] = 'AXIOM' if it['ty'] == 'thm.ax' else 'UNPROVED'
    f_data['cached_statuses'] = cached_statuses
    f_data['cached_errors'] = cached_errors

    if profile:
        p = Stats(pr)
        p.strip_dirs()
        p.sort_stats('cumtime')
        p.print_stats()

    return jsonify(f_data)


@app.route('/api/save-file', methods=['POST'])
def save_file():
    """Save given data to file.
    
    Input:
    * filename: name of the file.
    * content: content to save.
    
    """
    data = json.loads(request.get_data().decode("utf-8"))
    filename = data['filename']

    s = pyhol.export_pyhol(data['content'])
    with open(basic.save_user_file(filename), 'w+', encoding='utf-8') as f:
        f.write(s)

    # Invalidate cache for this file
    basic._source_hash_cache.pop(filename, None)
    if filename in basic.theory_cache:
        basic.theory_cache[filename].pop('timestamp', None)
        if isinstance(data.get('content'), dict):
            basic.theory_cache[filename]['imports'] = data['content'].get('imports', [])
            basic.theory_cache[filename]['domains'] = data['content'].get('domains', [])
            basic.theory_cache[filename]['description'] = data['content'].get('description', '')

    return jsonify({})


@app.route('/api/check-modify', methods=['POST'])
def check_modify():
    """Check a modified or new item for validity at its source position.

    Input:
    * filename: name of the file.
    * limit_index: (optional) index of the item in source content.
    * limit_ty, limit_name: (optional) fallback limit identifier.
    * line_length: maximum length of printed line.
    * item: item to be checked.

    Returns:
    * item: checked item (with display/edit/ext or error).

    """
    data = json.loads(request.get_data().decode("utf-8"))
    edit_item = copy.deepcopy(data['item'])
    line_length = data.get('line_length')
    filename = data['filename']
    limit_index = data.get('limit_index')
    limit_ty = data.get('limit_ty')
    limit_name = data.get('limit_name')

    with theory.fresh_theory():
        _prepare_theory_env(filename)
        raw_data = basic.load_pyhol_data(filename)
        raw_content = raw_data.get('content', [])
        declared = {it['name'] for it in raw_content if it.get('ty') in ('thm', 'thm.ax')}
        pending_sizes = []
        fun_errors = {}

        for idx, raw_item in enumerate(raw_content):
            if limit_index is not None and idx == limit_index:
                break
            if limit_index is None and limit_ty is not None and \
                    raw_item.get('ty') == limit_ty and raw_item.get('name') == limit_name:
                break
            _apply_source_step(raw_item, declared, pending_sizes, raw_content, fun_errors)

        item = items.parse_edit(copy.deepcopy(edit_item))
        derived_ext = ''

        if item.ty == 'def.ind':
            from core import fungen
            # Mutual blocks always raise the 'sum encoding' marker in
            # Fun._parse_groups even after syntax parsing succeeds; check
            # whether fungen can actually emit the block or clauses.
            has_mutual = item.groups is not None and hasattr(item, 'parsed_groups')
            has_clauses = bool(item.measures or item.relation is not None or item.size_change)
            if (item.error is None and has_clauses) or has_mutual:
                raw_dict = item.export_json()
                local_errors = {}
                try:
                    derived = fungen.expand_item(
                        copy.deepcopy(raw_dict), declared=declared, errors=local_errors)
                except Exception as err:
                    item.error = err
                    item.trace = traceback.format_exc()
                    derived = None
                if derived is not None:
                    derived_ext = '\n'.join(_apply_derived_group(derived, declared, local_errors))
                    item.error = None
                elif item.error is None or has_mutual:
                    err_msg = local_errors.get(item.name) or raw_dict.get('block_error')
                    if err_msg:
                        item.error = items.ItemException(err_msg)
                        item.trace = ''

        if item.error is None and not derived_ext:
            try:
                _register_parsed_item(item)
            except TheoryException as err:
                item.error = err
                item.trace = traceback.format_exc()

        with settings.global_setting(line_length=line_length):
            output_item = _safe_export_web(item, line_length, derived_ext=derived_ext)

    return jsonify({
        'item': output_item
    })


def _resolve_file_path(filename, require_exists=True):
    """Resolve a filename to an absolute path, dispatching on its extension.

    Names may or may not carry an extension:
    * .pyhol / .json (or bare): theory files managed by core.basic.
    * .imp (or bare): imperative program files under imperative/programs.

    With require_exists=False, returns the first plausible path even if
    the file does not exist yet (used when computing the target of a
    rename). Returns None if no candidate matches.

    """
    prog_dir = basic.program_dir()
    candidates = []
    if filename.endswith(('.pyhol', '.json')):
        candidates.append(basic.user_file(filename))
    elif filename.endswith('.imp'):
        candidates.append(os.path.join(prog_dir, filename))
    else:
        # Bare name: could be a theory or an .imp program.
        candidates.append(basic.user_file(filename))
        candidates.append(os.path.join(prog_dir, filename + '.imp'))
    for candidate in candidates:
        if require_exists and not os.path.exists(candidate):
            continue
        return candidate
    return None


@app.route('/api/remove-file', methods=['PUT'])
def remove_file():
    """Remove file with the given name.

    Input:
    * filename: name of the file (append .imp for imperative programs to also
      clean up their compiled .pyhol companion).

    """
    data = json.loads(request.get_data().decode("utf-8"))
    filename = data['filename']

    filepath = _resolve_file_path(filename)
    if filepath and os.path.exists(filepath):
        os.remove(filepath)
        if filepath.endswith('.imp'):
            companion = filepath[:-4] + '.pyhol'
            if os.path.exists(companion):
                os.remove(companion)
            base_name = os.path.basename(filepath)[:-4]
            basic.theory_cache.pop(base_name, None)
            cache_file = basic.status_cache_file(base_name)
            if os.path.exists(cache_file):
                os.remove(cache_file)

    # Invalidate cache for theory files
    basic._source_hash_cache.pop(filename, None)
    if filename in basic.theory_cache:
        del basic.theory_cache[filename]

    return jsonify({})


@app.route('/api/rename-file', methods=['POST'])
def rename_file():
    """Rename file from old name to new name.

    Input:
    * old: current name of the file.
    * new: new name of the file.
    * overwrite: (optional) whether overwriting an existing file is allowed.

    """
    data = json.loads(request.get_data().decode("utf-8"))
    old = data['old']
    new = data['new']

    if not old or not new:
        return jsonify({'ok': False, 'error': 'old and new names are required'})

    old_path = _resolve_file_path(old)
    new_path = _resolve_file_path(new, require_exists=False)
    if not old_path or not new_path:
        return jsonify({'ok': False, 'error': 'unsupported file type'})
    if not os.path.exists(old_path):
        return jsonify({'ok': False, 'error': 'file not found: %s' % old})
    if os.path.exists(new_path) and not data.get('overwrite'):
        return jsonify({'ok': False, 'error': 'file already exists: %s' % new})

    os.rename(old_path, new_path)
    if old_path.endswith('.imp') and new_path.endswith('.imp'):
        old_pyhol = old_path[:-4] + '.pyhol'
        new_pyhol = new_path[:-4] + '.pyhol'
        if os.path.exists(old_pyhol):
            os.rename(old_pyhol, new_pyhol)
        old_base = os.path.basename(old_path)[:-4]
        basic.theory_cache.pop(old_base, None)

    # Invalidate theory cache for the old name
    basic._source_hash_cache.pop(old, None)
    if old in basic.theory_cache:
        del basic.theory_cache[old]

    return jsonify({'ok': True})


# ==================== Validation ====================

@app.route('/api/validate-theory', methods=['POST'])
def validate_theory():
    """Validate all theorems in a theory file.

    Input:
    * filename: name of the theory file.
    * force: (optional) if true, ignore cache and re-validate.
    * trust: (optional) list of computation-oracle macro names admitted
      while replaying.  Omitted -> core.verify.COMPUTATION_ORACLES, the
      same default the CLI validator (validate_library.py) uses, so the
      IDE and the CLI agree.

    Returns:
    * statuses: dict of {name: status}.
    * errors: dict of {name: error_message} for failed theorems.
    * valid / axiom / unproved / failed / total: counts.

    """
    data = json.loads(request.get_data().decode("utf-8"))
    force = data.get('force', False)
    trust = data.get('trust')
    trust = frozenset(trust) if trust is not None else verify.COMPUTATION_ORACLES
    statuses, errors = verify.validate_theory(data['filename'], force=force,
                                              trust=trust)
    counts = {}
    for s in statuses.values():
        counts[s] = counts.get(s, 0) + 1
    return jsonify({
        'statuses': statuses,
        'errors': errors,
        'valid': counts.get('VALID', 0),
        'axiom': counts.get('AXIOM', 0),
        'unproved': counts.get('UNPROVED', 0),
        'failed': counts.get('STEP_FAILED', 0) + counts.get('DEP_FAILED', 0),
        'total': len(statuses)
    })


@app.route('/api/theorem-search', methods=['POST'])
def theorem_search():
    """Search theorems by name pattern within current theory context.
    
    Input:
    * theory_name: name of the theory.
    * thm_name: name of the theorem being proved (for context limit).
    * pattern: search pattern (case-insensitive substring).
    
    Returns:
    * results: list of {name, prop, attrs} for matching theorems.
    """
    data = json.loads(request.get_data().decode("utf-8"))
    pattern = data.get('pattern', '').lower()
    theory_name = data.get('theory_name', '')
    thm_name = data.get('thm_name', '')
    
    results = []
    with theory.fresh_theory():
        try:
            _load_theory_for_proof(theory_name, thm_name, {})
        except Exception:
            return jsonify({'results': []})
        
        for name in theory.thy.get_data("theorems"):
            if pattern and pattern not in name.lower():
                continue
            try:
                th = theory.get_theorem(name)
                attrs = theory.thy.get_attributes(name)
                results.append({
                    'name': name,
                    'prop': str(th.prop),
                    'attrs': list(attrs) if attrs else []
                })
            except Exception:
                pass
    
    return jsonify({'results': results[:30]})

@app.route('/api/theory-status', methods=['GET'])
def theory_status():
    """Return current proof statuses for all theorems."""
    return jsonify(basic.get_all_statuses())
