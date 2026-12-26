<template>
  <div class="proof-area">
    <!-- Header: theorem name + prop + close -->
    <div class="proof-header">
      <span class="proof-thm-name">{{ thm_name }}</span>
      <span class="proof-thm-prop">{{ formatProp }}</span>
      <span class="proof-gaps">{{ num_gaps }} gaps</span>
      <button class="btn btn-sm btn-outline-secondary" @click="show_trust = !show_trust"
              title="Computation oracles admitted this session">Oracles {{ trust_summary }}</button>
      <button class="btn btn-sm btn-outline-secondary" @click="emit('close-prove')" title="Close">✕</button>
    </div>

    <!-- Trust panel: admit/reject computation oracles -->
    <div v-if="show_trust" class="trust-panel">
      <div class="trust-row">
        <span class="trust-title">Admitted computation oracles</span>
        <span class="trust-hint">{{ trust_is_default ? 'backend default' : 'session override' }}</span>
        <button class="btn btn-sm btn-outline-secondary trust-reset" @click="resetTrust"
                :disabled="trust_is_default">Default</button>
        <button class="btn btn-sm btn-outline-primary trust-check" @click="check_trust">Full verify</button>
      </div>
      <div class="trust-items">
        <label v-for="name in known_oracles" :key="name" class="trust-item"
               :class="{admitted: isAdmitted(name)}">
          <input type="checkbox" :checked="isAdmitted(name)" @change="toggleOracle(name)"/>
          <span class="trust-name">{{ name }}</span>
        </label>
      </div>
      <div v-if="trust_report" class="trust-report">
        oracles used: {{ trust_report.oracles.length ? trust_report.oracles.join(', ') : 'none' }}
        &nbsp;|&nbsp; axioms: {{ trust_report.axioms.length ? trust_report.axioms.length : 'none' }}
        &nbsp;|&nbsp; gaps: {{ trust_report.num_gaps }}
      </div>
      <div v-if="trust_error" class="trust-error">{{ trust_error }}</div>
    </div>

    <!-- Proof lines (scrollable) -->
    <div class="proof-lines-scroll">
      <div v-if="proof !== undefined" class="proof-lines">
        <div v-for="(line, idx) in proof" :key="line.sid || idx"
             class="proof-line-row" :class="{'line-goal': goal === idx, 'line-fact': facts.includes(idx)}">
          <ProofLine :line="line" :is_goal="goal === idx"
                     :is_fact="facts.includes(idx)" :can_select="can_select(idx)"
                     @select-fact="mark_fact(idx)"
                     @select-goal="mark_goal(idx)"/>
        </div>
      </div>
      <div v-else class="proof-loading">Loading proof...</div>
    </div>

    <!-- Selection bar -->
    <div class="selection-bar">
      <template v-if="goal !== -1 && proof && proof[goal]">
        <span class="sel-goal">Goal: {{ proof[goal].sid }} ({{ formatProofLine(proof[goal]) }})</span>
        <button class="btn btn-sm btn-outline-secondary sel-clear" @click="goal = -1; match_thm()">✕</button>
      </template>
      <span v-else class="sel-goal">Goal: (none)</span>
      <template v-if="facts.length > 0 && proof">
        <span class="sel-facts">Facts: <span v-for="fi in facts" :key="fi" class="sel-fact" @click="mark_fact(fi)">{{ proof[fi]?.sid }}✕ </span></span>
      </template>
    </div>

    <!-- Tabs -->
    <div class="tab-bar">
      <button class="tab-btn" :class="{active: active_tab === 'suggest'}" @click="active_tab = 'suggest'">Suggest</button>
      <button class="tab-btn" :class="{active: active_tab === 'manual'}" @click="active_tab = 'manual'">Manual</button>
      <button class="tab-btn" :class="{active: active_tab === 'auto'}" @click="active_tab = 'auto'">Auto</button>
    </div>

    <!-- Tab content -->
    <div class="tab-content">
      <!-- Suggest tab -->
      <div v-if="active_tab === 'suggest'" class="suggest-tab">
        <div v-if="derive_suggestions.length > 0" class="suggest-group">
          <div class="suggest-group-title">→ Derive</div>
          <div v-for="(res, i) in derive_suggestions" :key="'d'+i" class="suggest-item" @click="apply_suggestion(res)">
            <span class="suggest-dir">→</span>
            <span class="suggest-method">{{ res.theorem || res.method_name }}</span>
            <span v-if="res._thm" class="suggest-thm">{{ res._thm }}</span>
            <span v-if="res._fact" class="suggest-result">⇒ {{ res._fact.join(' ') }}</span>
            <span v-if="!res._fact && res._needs_params" class="suggest-needs">needs: {{ res._needs_params.map(p => p.replace(/^param_/, '')).join(', ') }}</span>
            <span v-if="!res._fact && !res._needs_params && !res._goal" class="suggest-nopreview">(no preview)</span>
          </div>
        </div>
        <div v-if="rewrite_suggestions.length > 0" class="suggest-group">
          <div class="suggest-group-title">→ Rewrite</div>
          <div v-for="(res, i) in rewrite_suggestions" :key="'r'+i" class="suggest-item" @click="apply_suggestion(res)">
            <span class="suggest-dir">~</span>
            <span class="suggest-method">{{ res.theorem || res.method_name }}</span>
            <span v-if="res._thm" class="suggest-thm">{{ res._thm }}</span>
            <span v-if="res._fact" class="suggest-result">⇒ {{ res._fact.join(' ') }}</span>
          </div>
        </div>
        <div v-if="backward_suggestions.length > 0" class="suggest-group">
          <div class="suggest-group-title">← Backward</div>
          <div v-for="(res, i) in backward_suggestions" :key="'b'+i" class="suggest-item" @click="apply_suggestion(res)">
            <span class="suggest-dir">←</span>
            <span class="suggest-method">{{ res.theorem || res.method_name }}</span>
            <span v-if="res._thm" class="suggest-thm">{{ res._thm }}</span>
            <span v-if="res._goal" class="suggest-result">⇒ {{ res._goal.length === 0 ? 'closes' : res._goal.length + ' subgoals' }}</span>
            <span v-if="!res._fact && !res._goal && res._needs_params" class="suggest-needs">needs: {{ res._needs_params.map(p => p.replace(/^param_/, '')).join(', ') }}</span>
            <span v-if="!res._fact && !res._goal && !res._needs_params" class="suggest-nopreview">(no preview)</span>
          </div>
        </div>
        <div v-if="fuzzy_suggestions.length > 0" class="suggest-group">
          <details>
            <summary class="suggest-group-title">? Fuzzy ({{ fuzzy_suggestions.length }})</summary>
            <div v-for="(grp, gi) in fuzzy_suggestions" :key="'f'+gi" class="fuzzy-item">
              <div class="fuzzy-head">
                <span class="suggest-dir">?</span>
                <span class="suggest-method">{{ grp.theorem }}</span>
                <span v-if="grp._thm" class="suggest-thm">{{ grp._thm }}</span>
              </div>
              <div v-for="(m, mi) in grp.matches" :key="'m'+mi" class="fuzzy-match" @click="apply_suggestion(m)">
                <span class="fuzzy-facts">[{{ (m._facts || []).join(', ') }}]</span>
                <span v-if="m._goal" class="suggest-result">⇒ {{ m._goal.length === 0 ? 'closes' : m._goal.length + ' subgoals' }}</span>
                <span v-else-if="m._fact" class="suggest-result">⇒ {{ m._fact.join(' ') }}</span>
                <span v-else-if="m._needs_params" class="suggest-needs">needs: {{ m._needs_params.map(p => p.replace(/^param_/, '')).join(', ') }}</span>
              </div>
            </div>
          </details>
        </div>
        <div v-if="derive_suggestions.length === 0 && rewrite_suggestions.length === 0 && backward_suggestions.length === 0 && fuzzy_suggestions.length === 0" class="suggest-empty">
          Select a goal or fact to see suggestions
        </div>
      </div>

      <!-- Manual tab -->
      <div v-if="active_tab === 'manual'" class="manual-tab">
        <div class="manual-row">
          <label>Method:</label>
          <select v-model="manual_method" class="method-select" @change="resetManualParams">
            <option value="">-- select --</option>
            <optgroup v-if="manual_groups.forward.length" label="⟶ Forward (needs facts, no goal)">
              <option v-for="n in manual_groups.forward" :key="'mf'+n" :value="n">{{ n }}</option>
            </optgroup>
            <optgroup v-if="manual_groups.backward.length" label="← Backward (needs goal)">
              <option v-for="n in manual_groups.backward" :key="'mb'+n" :value="n">{{ n }}</option>
            </optgroup>
            <optgroup v-if="manual_groups.direct.length" label="Structural">
              <option v-for="n in manual_groups.direct" :key="'md'+n" :value="n">{{ n }}</option>
            </optgroup>
          </select>
        </div>
        <div v-if="manual_method && manual_param_specs.length > 0" class="manual-params">
          <div v-for="spec in manual_param_specs" :key="spec.name" class="param-row">
            <label class="param-label">
              {{ spec.name }}<span v-if="spec.optional || (spec.optional_with_facts && facts.length > 0)" class="param-opt">?</span>:
            </label>
            <template v-if="spec.kind === 'bool'">
              <input type="checkbox"
                     :checked="manual_params[spec.name] === 'true'"
                     @change="manual_params[spec.name] = $event.target.checked ? 'true' : 'false'"/>
            </template>
            <template v-else>
              <input v-model="manual_params[spec.name]" class="param-input"
                     :placeholder="spec.placeholder || spec.name"
                     @input="spec.kind === 'theorem' ? search_theorems(manual_params[spec.name]) : null"/>
              <div v-if="spec.kind === 'theorem' && theorem_results.length > 0" class="theorem-dropdown">
                <div v-for="tr in theorem_results" :key="tr.name" class="theorem-item"
                     @click="manual_params[spec.name] = tr.name; theorem_results = []">
                  <span class="th-name">{{ tr.name }}</span>
                  <span class="th-prop">{{ tr.prop }}</span>
                </div>
              </div>
            </template>
          </div>
        </div>
        <button v-if="manual_method" class="btn btn-sm btn-primary" @click="apply_manual_method"
                :disabled="!canApplyManual">
          Apply
        </button>
      </div>

      <!-- Auto tab (100% driven by backend method_meta.is_auto) -->
      <div v-if="active_tab === 'auto'" class="auto-tab">
        <div v-for="[name, desc] in auto_methods" :key="'auto'+name" class="auto-row">
          <button class="btn btn-sm btn-outline-primary auto-btn" @click="apply_auto(name)"
                  :disabled="goal === -1">{{ name }}</button>
          <span class="auto-desc">{{ desc }}</span>
        </div>
        <div v-if="auto_methods.length === 0" class="auto-empty">No automatic methods available.</div>
      </div>
    </div>

    <!-- Footer -->
    <div class="proof-footer">
      <span class="proof-status">{{ status_text }}</span>
      <button class="btn btn-sm btn-success" @click="emit_save">Save Proof</button>
    </div>
  </div>
</template>

<script setup>
import { ref, computed, onMounted } from 'vue'
import api from '../../api'
import ProofLine from './ProofLine.vue'
import {
  trustOverride, knownOracles,
  setKnownOracles, setEffectiveTrust,
  currentTrust, isAdmitted, toggleOracle, resetTrust, withTrust,
} from '../../api/trust'

const props = defineProps({
  theory_name: String,
  thm_name: String,
  vars: { type: Object, default: () => ({}) },
  prop: { type: [Array, Object, String], default: '' },
  old_steps: { type: Array, default: () => [] },
  editor: Object
})

const emit = defineEmits(['set-message', 'query', 'set-context', 'set-status', 'set-proof', 'save-steps', 'close-prove'])

const method_sig = ref({})
const method_list_params = ref({})
const method_direction = ref({})
const method_meta = ref({})
const index = ref(0)
const history = ref([])
const steps = ref([])
const goal = ref(-1)
const facts = ref([])
const proof = ref(undefined)
const open_goals = ref([])
const num_gaps = ref(0)
const search_res = ref([])
const fuzzy_res = ref([])
const active_tab = ref('suggest')
const manual_method = ref('')
const manual_params = ref({})
const theorem_results = ref([])

const show_trust = ref(false)
const trust_report = ref(null)
const trust_error = ref('')

const trust_names = computed(() => currentTrust() ?? knownOracles.value)
const trust_is_default = computed(() => trustOverride.value === null)
const trust_summary = computed(
  () => trust_names.value.length + '/' + knownOracles.value.length)

const check_trust = async () => {
  trust_error.value = ''
  trust_report.value = null
  try {
    const res = await api.post('/v2/trust-report', withTrust({
      theory_name: props.theory_name, thm_name: props.thm_name,
      vars: props.vars, prop: props.prop,
      steps: steps.value, index: index.value,
    }))
    if (res.data.error) {
      trust_error.value = res.data.error.err_str || String(res.data.error)
    } else {
      trust_report.value = res.data
      setEffectiveTrust(res.data.trust)
    }
  } catch (e) {
    trust_error.value = 'trust report failed'
  }
}

const listFieldsFor = (mn) => {
  const m = method_meta.value[mn]
  if (m && Array.isArray(m.list_params)) return new Set(m.list_params)
  return new Set(method_list_params.value[mn] || [])
}

const paramsFor = (mn) => {
  const m = method_meta.value[mn]
  if (m && Array.isArray(m.params)) return m.params
  const sig = method_sig.value[mn] || []
  const lp = listFieldsFor(mn)
  return sig.map(p => ({
    name: p,
    kind: p === 'theorem' ? 'theorem' : (lp.has(p) ? 'list' : (p === 'sym' ? 'bool' : 'text')),
    optional: p === 'sym',
  }))
}

const directionsFor = (mn) => {
  const m = method_meta.value[mn]
  if (m && Array.isArray(m.directions)) return m.directions
  return method_direction.value[mn] || ['backward']
}

const isFactRewrite = (r) => r.method_name === 'rewrite' && r.target === 'fact'
const isGoalRewrite = (r) => r.method_name === 'rewrite' && r.target !== 'fact'

const manual_param_specs = computed(() => {
  if (!manual_method.value) return []
  return paramsFor(manual_method.value).filter(spec => {
    if (spec.mode === 'goal' && goal.value === -1) return false
    if (spec.mode === 'fact' && goal.value !== -1) return false
    return true
  })
})

const resetManualParams = () => {
  theorem_results.value = []
  const next = {}
  for (const spec of paramsFor(manual_method.value)) {
    if (spec.default !== undefined) next[spec.name] = spec.default
  }
  manual_params.value = next
}

const canApplyManual = computed(() => {
  if (!manual_method.value) return false
  const dirs = directionsFor(manual_method.value)
  if (goal.value !== -1) {
    return dirs.includes('backward') || dirs.includes('direct')
  }
  if (facts.value.length > 0 && dirs.includes('forward')) return true
  if (dirs.includes('direct') && open_goals.value.length > 0) return true
  return false
})

const manual_groups = computed(() => {
  const names = Object.keys(method_meta.value).length > 0
    ? Object.keys(method_meta.value).sort()
    : Object.keys(method_sig.value).sort()
  const groups = { forward: [], backward: [], direct: [] }
  for (const n of names) {
    const d = directionsFor(n)
    if (d.includes('forward')) groups.forward.push(n)
    if (d.includes('backward')) groups.backward.push(n)
    if (d.includes('direct')) groups.direct.push(n)
  }
  return groups
})

const auto_methods = computed(() => {
  const out = []
  for (const name of Object.keys(method_meta.value).sort()) {
    const m = method_meta.value[name]
    if (m && m.is_auto) out.push([name, m.description || ''])
  }
  return out
})

const derive_suggestions = computed(() => {
  if (goal.value !== -1) return []
  return search_res.value.filter(r => !r.fuzzy && !isFactRewrite(r))
})

const rewrite_suggestions = computed(() => {
  if (goal.value !== -1) {
    return search_res.value.filter(r => !r.fuzzy && isGoalRewrite(r))
  }
  return search_res.value.filter(r => !r.fuzzy && isFactRewrite(r))
})

const backward_suggestions = computed(() => {
  if (goal.value === -1) return []
  return search_res.value.filter(r => !r.fuzzy && !isGoalRewrite(r))
})

const fuzzy_suggestions = computed(() => {
  const groups = new Map()
  for (const r of fuzzy_res.value) {
    if (!r.fuzzy) continue
    const key = r.method_name + '::' + (r.theorem || '')
    if (!groups.has(key)) {
      groups.set(key, { method_name: r.method_name, theorem: r.theorem || r.method_name, _thm: r._thm, matches: [] })
    }
    groups.get(key).matches.push(r)
  }
  return Array.from(groups.values())
})

const formatProp = computed(() => {
  if (!props.prop) return ''
  if (typeof props.prop === 'string') return props.prop
  if (Array.isArray(props.prop)) return props.prop.map(item => {
    if (typeof item === 'string') return item
    if (item && item.text) return item.text
    return ''
  }).join(' ')
  return String(props.prop)
})

const formatDisplay = (d) => {
  if (!d) return ''
  if (typeof d === 'string') return d
  if (Array.isArray(d)) return d.map(formatDisplay).join('')
  if (d.text) return d.text
  return ''
}

const formatProofLine = (line) => {
  if (!line) return ''
  if (line.th_hl) return formatDisplay(line.th_hl)
  if (line.th) {
    if (typeof line.th === 'string') return line.th
    if (Array.isArray(line.th)) return line.th.map(item => {
      if (typeof item === 'string') return item
      if (item && item.text) return item.text
      return ''
    }).join(' ')
    return String(line.th)
  }
  return ''
}

const can_depend_on = (aIdStr, bIdStr) => {
  const A = (aIdStr || '').split('.').map(Number)
  const B = (bIdStr || '').split('.').map(Number)
  if (!A.length || !B.length) return true
  if (B.length > A.length) return false
  if (A.slice(0, B.length - 1).join('.') !== B.slice(0, B.length - 1).join('.')) return false
  return B[B.length - 1] < A[A.length - 1]
}

const can_select = (idx) => {
  if (!proof.value || idx < 0 || idx >= proof.value.length) return false
  const line = proof.value[idx]
  if (!line) return false
  if (goal.value === idx) return false
  if (goal.value !== -1) {
    return can_depend_on(proof.value[goal.value].id, line.id)
  }
  if (facts.value.length > 0) {
    const anchor = proof.value[facts.value[0]]
    return can_depend_on(line.id, anchor.id)
  }
  return true
}

const mark_fact = (line_no) => {
  if (!proof.value) return
  const line = proof.value[line_no]
  if (!line) return

  const i = facts.value.indexOf(line_no)
  if (i !== -1) {
    facts.value.splice(i, 1)
  } else {
    if (goal.value === line_no) {
      goal.value = -1
      facts.value = [line_no]
      match_thm()
      return
    }
    if (!can_select(line_no)) return
    facts.value.push(line_no)
  }
  match_thm()
}

const mark_goal = (line_no) => {
  if (!proof.value) return
  const line = proof.value[line_no]
  if (!line || !line.is_goal) return

  if (goal.value === line_no) {
    goal.value = -1
    facts.value = []
  } else {
    const fi = facts.value.indexOf(line_no)
    if (fi !== -1) facts.value.splice(fi, 1)
    goal.value = line_no
    facts.value = []
  }
  match_thm()
}

const current_state = (allowDirect = false) => {
  const hasSel = goal.value !== -1 || facts.value.length > 0
  if (!hasSel && !(allowDirect && open_goals.value.length > 0)) return undefined
  const fact_arr = facts.value.map(i => proof.value[i].sid)
  const goal_val = goal.value !== -1 ? proof.value[goal.value].sid : null
  return withTrust({
    theory_name: props.theory_name,
    thm_name: props.thm_name,
    vars: props.vars,
    prop: props.prop,
    steps: steps.value,
    index: index.value,
    step: { goal: goal_val, facts: fact_arr },
  })
}

const match_thm = async () => {
  const input = current_state(false)
  if (input === undefined) {
    search_res.value = []
    fuzzy_res.value = []
    emit('set-context', { ctxt: {}, history: history.value, history_idx: index.value, open_goals: open_goals.value })
    return
  }
  try {
    let endpoint
    if (goal.value === -1 && facts.value.length > 0) {
      endpoint = '/v2/forward-search'
    } else if (goal.value !== -1) {
      endpoint = '/v2/backward-search'
    } else {
      search_res.value = []
      fuzzy_res.value = []
      return
    }
    const response = await api.post(endpoint, {
      ...input,
      goal: input.step.goal,
      facts: input.step.facts,
    })
    search_res.value = response.data.results || []
    fuzzy_res.value = response.data.fuzzy || []
    emit('set-context', {
      ctxt: response.data.ctxt || {},
      history: history.value,
      history_idx: index.value,
      open_goals: open_goals.value
    })
  } catch (err) {
    search_res.value = []
    fuzzy_res.value = []
  }
}

const apply_suggestion = (res) => {
  const args = {}
  if (res.theorem) args.theorem = res.theorem
  if (res.sym) args.sym = res.sym
  if (res.var) args.var = res.var
  if (res.facts) args.facts = res.facts
  if (res.target) args.target = res.target
  if (res.source) args.source = res.source
  const desc = { thm: res._thm || '', result: '' }
  if (res._goal) desc.result = '⇒ ' + (res._goal.length === 0 ? 'closes' : res._goal.length + ' subgoals')
  else if (res._fact) desc.result = '⇒ ' + (Array.isArray(res._fact) ? res._fact.join(' ') : res._fact)
  if (res._needs_params) desc.needs = res._needs_params.map(p => p.replace(/^param_/, ''))
  if (desc.thm || desc.result || desc.needs) args._desc = desc
  apply_method(res.method_name, args, { fromSuggestion: true })
}

const apply_method = async (method_name, args = {}, opts = {}) => {
  const dirs = directionsFor(method_name)
  const allowDirect = dirs.includes('direct')
  const input = current_state(allowDirect)
  if (!input) {
    emit('set-message', { type: 'error', data: 'No goal or fact selected: click a line first' })
    return
  }
  input.step.method_name = method_name
  if (goal.value !== -1 && args.goal !== undefined && args.goal !== null) {
    input.step.goal = args.goal
  }
  if (args.facts !== undefined) input.step.facts = args.facts

  const specs = paramsFor(method_name)
  const specNames = new Set(specs.map(s => s.name))
  // Copy any extra method args (target, source, cases_thm, loc, ...)
  for (const [k, v] of Object.entries(args)) {
    if (k === '_desc' || k === 'goal' || k === 'facts') continue
    if (v !== undefined && v !== '') input.step[k] = v
  }

  const missingRequired = []
  for (const spec of specs) {
    const val = input.step[spec.name]
    if (val !== undefined && val !== '') continue
    if (spec.default !== undefined && opts.fromSuggestion) continue
    const isOptionalNow = spec.optional || (spec.optional_with_facts && input.step.facts && input.step.facts.length > 0)
    if (!isOptionalNow && !opts.fromSuggestion) {
      missingRequired.push(spec.name)
    } else if (spec.default !== undefined && !(spec.name in input.step)) {
      input.step[spec.name] = spec.default
    }
  }
  // Remove empty non-sig strings
  for (const name of specNames) {
    if (input.step[name] === '') delete input.step[name]
  }

  if (missingRequired.length > 0) {
    const query_result = await new Promise((resolve, reject) => {
      emit('query', {
        title: 'Parameters for ' + method_name,
        fields: missingRequired,
        list_fields: [...listFieldsFor(method_name)],
        resolve, reject,
      })
    })
    if (query_result === undefined) return
    for (const k in query_result) {
      if (query_result[k] !== '') input.step[k] = query_result[k]
    }
  }
  await apply_method_ajax(input, args._desc)
}

const apply_manual_method = async () => {
  if (!manual_method.value) return
  const method_name = manual_method.value
  const args = {}
  for (const [k, v] of Object.entries(manual_params.value)) {
    if (v !== undefined && v !== '') args[k] = v
  }
  const dirs = directionsFor(method_name)
  if (dirs.includes('backward') && dirs.includes('forward') && goal.value === -1) {
    args.target = 'fact'
  }
  await apply_method(method_name, args)
  resetManualParams()
}

const apply_auto = (method_name) => {
  apply_method(method_name, {})
}

const apply_method_ajax = async (input, desc = null) => {
  emit('set-status', { status: 'Running' })
  try {
    const result = await api.post('/v2/apply-method', input)
    if ('query' in result.data) {
      let qTitle = 'Parameters for ' + input.step.method_name
      if (input.step.theorem) qTitle += ': ' + input.step.theorem
      const rawFields = result.data.query || []
      const displayToRaw = {}
      const fields = rawFields.map(raw => {
        const disp = raw.startsWith('param_') ? raw.slice(6) : raw
        displayToRaw[disp] = raw
        return disp
      })
      const hints = {}
      const rawHints = result.data.query_hints || {}
      for (const [k, v] of Object.entries(rawHints)) {
        hints[k.startsWith('param_') ? k.slice(6) : k] = v
      }
      const query_result = await new Promise((resolve, reject) => {
        emit('query', {
          title: qTitle,
          desc: desc,
          fields,
          list_fields: [...listFieldsFor(input.step.method_name)],
          hints,
          resolve, reject,
        })
      })
      if (query_result !== undefined) {
        for (const disp in query_result) {
          const rawKey = displayToRaw[disp] || disp
          input.step[rawKey] = query_result[disp]
        }
        await apply_method_ajax(input, desc)
      }
    } else if ('error' in result.data) {
      emit('set-message', { type: 'error', data: result.data.error.err_type + ': ' + result.data.error.err_str })
    } else {
      if (result.data.new_items) {
        const nis = result.data.new_items
        input.step.new_ids = nis.map(ni => ni.sid)
        input.step.new_items = nis
      }
      if (input.step.facts && input.step.facts.length === 0) { delete input.step.facts }
      steps.value = steps.value.slice(0, index.value)
      steps.value.push(input.step)
      await gotoStep(index.value + 1, false, true)
    }
  } catch (err) {
    emit('set-message', { type: 'error', data: 'Error applying method' })
  }
}

const search_theorems = async (pattern) => {
  if (!pattern || pattern.length < 2) { theorem_results.value = []; return }
  try {
    const res = await api.post('/theorem-search', {
      theory_name: props.theory_name, thm_name: props.thm_name, pattern: pattern
    })
    theorem_results.value = res.data.results || []
  } catch (e) { theorem_results.value = [] }
}

const gotoStep = async (new_index, set_selected, update_history = false) => {
  index.value = new_index
  const data = withTrust({
    theory_name: props.theory_name, thm_name: props.thm_name,
    vars: props.vars, prop: props.prop, steps: steps.value, index: index.value
  })
  try {
    const response = await api.post('/v2/init-saved-proof', data)
    if (response.data.error) {
      emit('set-message', { type: 'error', data: response.data.error })
      return
    }
    const state = response.data.state
    const new_history = response.data.history || []
    if (update_history) { history.value = new_history }
    num_gaps.value = state.num_gaps
    method_sig.value = state.method_sig || {}
    method_list_params.value = state.method_list_params || {}
    method_direction.value = state.method_direction || {}
    method_meta.value = state.method_meta || {}
    setKnownOracles(state.known_oracles)
    setEffectiveTrust(state.trust)
    proof.value = state.proof
    open_goals.value = state.open_goals || []
    emit('set-context', {
      ctxt: {},
      history: history.value,
      history_idx: index.value,
      open_goals: open_goals.value
    })
    facts.value = []
    if (index.value >= history.value.length) {
      goal.value = compute_new_goal(0)
    } else {
      goal.value = get_line_no_from_sid(history.value[index.value].goal)
      const hist_facts = history.value[index.value].facts
      if (hist_facts !== undefined) {
        for (let i = 0; i < hist_facts.length; i++) {
          const fact_no = get_line_no_from_sid(hist_facts[i])
          if (can_select(fact_no)) { facts.value.push(fact_no) }
        }
      }
    }
    match_thm()
  } catch (err) { emit('set-message', { type: 'error', data: 'Error loading proof state' }) }
}

const compute_new_goal = (start) => {
  if (!proof.value) return -1
  for (let i = start; i < proof.value.length; i++) {
    if (proof.value[i].is_goal) return i
  }
  return -1
}

const get_line_no_from_sid = (id) => {
  if (!proof.value) return -1
  for (let i = 0; i < proof.value.length; i++) {
    if (proof.value[i].sid === id) return i
  }
  return -1
}

const step_backward = () => { if (index.value > 0) gotoStep(index.value - 1) }
const step_forward = () => { if (index.value < history.value.length) gotoStep(index.value + 1) }

const status_text = ref('')

const emit_save = () => {
  emit('save-steps', JSON.parse(JSON.stringify(steps.value)))
}

const init_proof = async () => {
  if (!props.old_steps || props.old_steps.length === 0) {
    steps.value = []; history.value = []; await gotoStep(0, false, true)
  } else {
    steps.value = JSON.parse(JSON.stringify(props.old_steps))
    await gotoStep(steps.value.length, false, true)
  }
}

onMounted(() => { if (props.prop) init_proof() })

defineExpose({ apply_method, gotoStep, step_backward, step_forward, proof, num_gaps, steps, init_proof })
</script>

<style scoped>
.proof-area { display: flex; flex-direction: column; height: 100%; overflow: hidden; }
.proof-header { display: flex; align-items: center; gap: 8px; padding: 6px 10px; background: #f0f4ff; border-bottom: 1px solid #d0d7de; flex-shrink: 0; }
.proof-thm-name { font-weight: 700; font-size: 13px; color: #333; flex-shrink: 0; }
.proof-thm-prop { font-family: Consolas, monospace; font-size: 12px; color: #555; flex: 1; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.proof-gaps { font-size: 11px; color: #c0392b; flex-shrink: 0; }
.trust-panel { flex-shrink: 0; border-bottom: 1px solid #d0d7de; background: #fffdf5; padding: 6px 10px; font-size: 12px; }
.trust-row { display: flex; align-items: center; gap: 8px; }
.trust-title { font-weight: 700; color: #8a6d1a; }
.trust-hint { color: #999; font-size: 11px; }
.trust-reset, .trust-check { margin-left: auto; padding: 1px 8px; font-size: 11px; }
.trust-check { margin-left: 4px; }
.trust-items { display: flex; flex-wrap: wrap; gap: 2px 12px; margin: 6px 0 2px; }
.trust-item { display: flex; align-items: center; gap: 4px; font-family: Consolas, monospace; color: #999; }
.trust-item.admitted { color: #1a1a1a; }
.trust-name { font-size: 11px; }
.trust-report { color: #2e7d32; font-size: 11px; margin-top: 4px; }
.trust-error { color: #c0392b; font-size: 11px; margin-top: 4px; }
.proof-lines-scroll { flex: 1; overflow-y: auto; padding: 4px 8px; min-height: 0; }
.proof-lines { font-family: Consolas, monospace; }
.proof-line-row { cursor: pointer; padding: 1px 4px; border-radius: 3px; }
.proof-line-row:hover { background: #f0f0f0; }
.selection-bar { display: flex; align-items: center; gap: 8px; padding: 4px 10px; border-top: 1px solid #e0e0e0; border-bottom: 1px solid #e0e0e0; font-size: 12px; flex-shrink: 0; flex-wrap: wrap; }
.sel-goal { color: #c0392b; }
.sel-facts { color: #856404; }
.sel-fact { cursor: pointer; }
.sel-clear { padding: 0 4px; font-size: 10px; }
.tab-bar { display: flex; border-bottom: 1px solid #dee2e6; flex-shrink: 0; }
.tab-btn { padding: 4px 12px; border: none; background: none; cursor: pointer; font-size: 13px; color: #666; border-bottom: 2px solid transparent; }
.tab-btn.active { color: #007bff; border-bottom-color: #007bff; font-weight: 600; }
.tab-content { flex-shrink: 0; max-height: 40%; overflow-y: auto; padding: 6px 10px; }
.suggest-group { margin-bottom: 8px; }
.suggest-group-title { font-size: 11px; font-weight: 700; color: #888; text-transform: uppercase; margin-bottom: 3px; }
.suggest-item { display: flex; align-items: baseline; gap: 6px; padding: 3px 6px; cursor: pointer; border-radius: 3px; font-size: 12px; }
.suggest-item:hover { background: #e8f0fe; }
.suggest-dir { font-weight: 700; min-width: 20px; }
.suggest-method { font-family: Consolas, monospace; color: #1a73e8; }
.suggest-thm { font-family: Consolas, monospace; color: #666; font-size: 11px; }
.suggest-result { font-family: Consolas, monospace; color: #333; }
.suggest-needs { color: #e67e22; font-size: 11px; }
.suggest-nopreview { color: #aaa; font-style: italic; }
.suggest-empty { color: #999; font-size: 12px; padding: 8px; }
.suggest-group summary { cursor: pointer; }
.fuzzy-item { margin: 4px 0 6px 6px; border-left: 2px solid #e0e0e0; padding-left: 6px; }
.fuzzy-head { display: flex; align-items: baseline; gap: 6px; font-size: 12px; }
.fuzzy-match { display: flex; align-items: baseline; gap: 6px; padding: 2px 6px; cursor: pointer; border-radius: 3px; font-size: 11px; }
.fuzzy-match:hover { background: #fdf3e0; }
.fuzzy-facts { font-family: Consolas, monospace; color: #856404; }
.manual-row { display: flex; align-items: center; gap: 6px; margin-bottom: 6px; }
.manual-row label { font-size: 12px; color: #666; min-width: 50px; }
.method-select { font-size: 12px; padding: 2px 4px; flex: 1; }
.manual-params { margin-bottom: 6px; }
.param-row { position: relative; margin-bottom: 4px; display: flex; align-items: center; gap: 6px; }
.param-label { font-size: 11px; color: #666; min-width: 72px; }
.param-opt { color: #999; }
.param-input { font-size: 12px; padding: 2px 6px; border: 1px solid #ccc; border-radius: 3px; width: 220px; }
.theorem-dropdown { position: absolute; top: 100%; left: 78px; z-index: 100; background: white; border: 1px solid #ccc; border-radius: 3px; max-height: 200px; overflow-y: auto; width: calc(100% - 78px); box-shadow: 0 2px 4px rgba(0,0,0,0.1); }
.theorem-item { padding: 3px 8px; cursor: pointer; font-size: 11px; display: flex; gap: 8px; }
.theorem-item:hover { background: #e8f0fe; }
.th-name { font-family: Consolas, monospace; color: #1a73e8; flex-shrink: 0; }
.th-prop { font-family: Consolas, monospace; color: #666; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.auto-tab { display: flex; flex-direction: column; gap: 4px; }
.auto-row { display: flex; align-items: center; gap: 8px; }
.auto-btn { width: fit-content; }
.auto-desc { font-size: 11px; color: #888; }
.auto-empty { color: #999; font-size: 12px; font-style: italic; }
.proof-footer { display: flex; align-items: center; justify-content: space-between; padding: 4px 10px; border-top: 1px solid #dee2e6; background: #f8f9fa; flex-shrink: 0; }
.proof-status { font-size: 11px; color: #666; }
.proof-loading { padding: 20px; color: #999; }
</style>
