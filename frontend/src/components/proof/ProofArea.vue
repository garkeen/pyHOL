<template>
  <div class="proof-area">
    <div class="proof-header">
      <span v-if="item_index >= 0" class="proof-idx">{{ item_index }}</span>
      <span v-if="inlineHistory" class="proof-kind">THEOREM</span>
      <span class="proof-thm-name">{{ thm_name }}</span>
      <span v-if="item_status" class="proof-st" :class="'pst-' + item_status.toLowerCase()">{{ statusIcon(item_status) }}</span>
      <span class="proof-thm-prop" :title="formatProp">{{ formatProp }}</span>
      <span class="proof-gaps" :class="num_gaps === 0 ? 'ok' : 'open'">{{ num_gaps }} gaps</span>

      <div ref="trustWrapRef" class="trust-wrap">
        <button class="ph-btn ph-btn-xs" :class="{ active: show_trust }" @click.stop="show_trust = !show_trust" title="Computation oracles admitted this session">
          Oracles {{ trust_summary }}
        </button>
        <div v-if="show_trust" class="trust-panel" @click.stop>
          <div class="trust-row">
            <span class="trust-title">Admitted oracles</span>
            <span class="trust-hint">{{ trust_is_default ? 'default' : 'override' }}</span>
            <div class="trust-btns">
              <button class="ph-btn ph-btn-xs" @click="resetTrust" :disabled="trust_is_default">Default</button>
              <button class="ph-btn ph-btn-xs ph-btn-primary" @click="check_trust">Full verify</button>
            </div>
          </div>
          <div class="trust-items">
            <label v-for="name in known_oracles" :key="name" class="ph-check-row" :class="{ admitted: isAdmitted(name) }">
              <input type="checkbox" :checked="isAdmitted(name)" @change="toggleOracle(name)" />
              <span>{{ name }}</span>
            </label>
          </div>
          <div v-if="trust_report" class="trust-report">
            oracles used: {{ trust_report.oracles.length ? trust_report.oracles.join(', ') : 'none' }}
            &nbsp;|&nbsp; axioms: {{ trust_report.axioms.length ? trust_report.axioms.length : 'none' }}
            &nbsp;|&nbsp; gaps: {{ trust_report.num_gaps }}
          </div>
          <div v-if="trust_error" class="trust-error">{{ trust_error }}</div>
        </div>
      </div>

      <button
        v-if="inlineHistory"
        class="ph-btn ph-btn-xs"
        :class="{ 'ph-btn-active': historyOpen }"
        @click="historyOpen = !historyOpen"
        title="Toggle History & Open Goals rail"
      >History {{ history.length ? `(${history.length})` : '' }}</button>
      <button v-if="showEditSwitch" class="ph-btn ph-btn-xs" @click="emit('switch-edit')" title="Switch to Edit">Edit</button>
      <button class="ph-btn ph-btn-xs ph-btn-ghost" @click="emit('close-prove')" title="Close">✕</button>
    </div>

    <div class="proof-body-split">
      <div class="proof-main-col">
        <div ref="proofLinesScrollRef" class="proof-lines-scroll">
          <div v-if="proof !== undefined" class="proof-lines">
            <div
              v-for="(line, idx) in proof"
              :key="(line.id || idx) + ':' + (line.sid ?? '')"
              :data-proof-idx="idx"
              v-memo="[line, goal === idx, factsSet.has(idx), selectableFlags[idx]]"
              class="proof-line-row"
              :class="{ 'line-goal': goal === idx, 'line-fact': factsSet.has(idx) }"
            >
              <ProofLine
                :line="line"
                :is_goal="goal === idx"
                :is_fact="factsSet.has(idx)"
                :can_select="selectableFlags[idx]"
                @select-fact="mark_fact(idx)"
                @select-goal="mark_goal(idx)"
              />
            </div>
          </div>
          <div v-else class="proof-loading">Loading proof...</div>
        </div>

        <div class="selection-bar">
          <template v-if="goal !== -1 && proof && proof[goal]">
            <span class="sel-goal" :title="formatProofLine(proof[goal])">Goal #{{ proof[goal].sid }} ({{ formatProofLine(proof[goal]) }})</span>
            <button class="ph-btn ph-btn-xs ph-btn-ghost" @click="goal = -1; match_thm()" title="Clear goal">✕</button>
          </template>
          <span v-else class="sel-none">Goal: (none)</span>
          <template v-if="facts.length > 0 && proof">
            <span class="sel-facts">
              Facts:
              <span v-for="fi in facts" :key="fi" class="sel-fact" @click="mark_fact(fi)">{{ proof[fi]?.sid }}✕</span>
            </span>
          </template>
          <span v-if="searching" class="sel-searching">Searching...</span>
        </div>

        <div class="tab-bar">
          <button class="tab-btn" :class="{ active: active_tab === 'suggest' }" @click="active_tab = 'suggest'">
            Suggest<span v-if="suggestCount > 0" class="tab-count">{{ suggestCount }}</span>
          </button>
          <button class="tab-btn" :class="{ active: active_tab === 'manual' }" @click="active_tab = 'manual'">Manual</button>
          <button class="tab-btn" :class="{ active: active_tab === 'auto' }" @click="active_tab = 'auto'">Auto</button>
        </div>

        <div class="tab-content" :class="{ 'tab-compact': active_tab === 'suggest' && goal === -1 && facts.length === 0 && !suggestCount && !searching }">
          <div v-if="active_tab === 'suggest'" class="suggest-tab">
            <div v-if="derive_suggestions.length > 0" class="suggest-group">
              <div class="suggest-group-title">→ Derive</div>
              <div v-for="(res, i) in derive_suggestions" :key="'d' + i" class="suggest-item" @click="apply_suggestion(res)">
                <span class="suggest-dir">→</span>
                <span class="suggest-method">{{ res.theorem || res.method_name }}</span>
                <span v-if="res._thm" class="suggest-thm">{{ res._thm }}</span>
                <span v-if="res._fact" class="suggest-result">⇒ {{ res._fact.join(' ') }}</span>
                <span v-if="!res._fact && res._needs_params" class="suggest-needs">needs: {{ res._needs_params.map(p => p.replace(/^param_/, '')).join(', ') }}</span>
                <span v-if="!res._fact && !res._needs_params && !res._goal" class="suggest-nopreview">(no preview)</span>
              </div>
            </div>
            <div v-if="rewrite_suggestions.length > 0" class="suggest-group">
              <div class="suggest-group-title">~ Rewrite</div>
              <div v-for="(res, i) in rewrite_suggestions" :key="'r' + i" class="suggest-item" @click="apply_suggestion(res)">
                <span class="suggest-dir">~</span>
                <span class="suggest-method">{{ res.theorem || res.method_name }}</span>
                <span v-if="res._thm" class="suggest-thm">{{ res._thm }}</span>
                <span v-if="res._fact" class="suggest-result">⇒ {{ res._fact.join(' ') }}</span>
              </div>
            </div>
            <div v-if="backward_suggestions.length > 0" class="suggest-group">
              <div class="suggest-group-title">← Backward</div>
              <div v-for="(res, i) in backward_suggestions" :key="'b' + i" class="suggest-item" @click="apply_suggestion(res)">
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
                <div v-for="(grp, gi) in fuzzy_suggestions" :key="'f' + gi" class="fuzzy-item">
                  <div class="fuzzy-head">
                    <span class="suggest-dir">?</span>
                    <span class="suggest-method">{{ grp.theorem }}</span>
                    <span v-if="grp._thm" class="suggest-thm">{{ grp._thm }}</span>
                  </div>
                  <div v-for="(m, mi) in grp.matches" :key="'m' + mi" class="fuzzy-match" @click="apply_suggestion(m)">
                    <span class="fuzzy-facts">[{{ (m._facts || []).join(', ') }}]</span>
                    <span v-if="m._goal" class="suggest-result">⇒ {{ m._goal.length === 0 ? 'closes' : m._goal.length + ' subgoals' }}</span>
                    <span v-else-if="m._fact" class="suggest-result">⇒ {{ m._fact.join(' ') }}</span>
                    <span v-else-if="m._needs_params" class="suggest-needs">needs: {{ m._needs_params.map(p => p.replace(/^param_/, '')).join(', ') }}</span>
                  </div>
                </div>
              </details>
            </div>
            <div v-if="searching && !suggestCount" class="suggest-empty">Searching suggestions...</div>
            <div v-else-if="!derive_suggestions.length && !rewrite_suggestions.length && !backward_suggestions.length && !fuzzy_suggestions.length" class="suggest-empty">
              {{ goal !== -1 || facts.length ? 'No matching suggestions for current selection.' : 'Select a goal or fact to see suggestions' }}
            </div>
          </div>

          <div v-if="active_tab === 'manual'" class="manual-tab">
            <div class="manual-row">
              <label class="manual-lbl">Method:</label>
              <select v-model="manual_method" class="ph-input method-select" @change="resetManualParams">
                <option value="">-- select --</option>
                <optgroup v-if="manual_groups.forward.length" label="⟶ Forward (needs facts, no goal)">
                  <option v-for="n in manual_groups.forward" :key="'mf' + n" :value="n">{{ n }}</option>
                </optgroup>
                <optgroup v-if="manual_groups.backward.length" label="← Backward (needs goal)">
                  <option v-for="n in manual_groups.backward" :key="'mb' + n" :value="n">{{ n }}</option>
                </optgroup>
                <optgroup v-if="manual_groups.direct.length" label="Structural">
                  <option v-for="n in manual_groups.direct" :key="'md' + n" :value="n">{{ n }}</option>
                </optgroup>
              </select>
              <button v-if="manual_method && manual_param_specs.length === 0" class="ph-btn ph-btn-sm ph-btn-primary" @click="apply_manual_method" :disabled="!canApplyManual">
                Apply
              </button>
            </div>
            <div v-if="manual_method && manual_param_specs.length > 0" class="manual-params">
              <div v-for="spec in manual_param_specs" :key="spec.name" class="param-row">
                <label class="param-label">
                  {{ spec.name }}<span v-if="spec.optional || (spec.optional_with_facts && facts.length > 0)" class="param-opt">?</span>:
                </label>
                <input
                  v-if="spec.kind === 'bool'"
                  type="checkbox"
                  :checked="manual_params[spec.name] === 'true'"
                  @change="manual_params[spec.name] = $event.target.checked ? 'true' : 'false'"
                />
                <div v-else class="param-input-wrap">
                  <input
                    v-model="manual_params[spec.name]"
                    class="ph-input param-input"
                    :placeholder="spec.placeholder || spec.name"
                    @input="spec.kind === 'theorem' ? search_theorems(manual_params[spec.name]) : null"
                  />
                  <div v-if="spec.kind === 'theorem' && theorem_results.length > 0" class="theorem-dropdown">
                    <div v-for="tr in theorem_results" :key="tr.name" class="theorem-item" @click="manual_params[spec.name] = tr.name; theorem_results = []">
                      <span class="th-name">{{ tr.name }}</span>
                      <span class="th-prop">{{ tr.prop }}</span>
                    </div>
                  </div>
                </div>
              </div>
              <div class="manual-apply-row">
                <button class="ph-btn ph-btn-sm ph-btn-primary" @click="apply_manual_method" :disabled="!canApplyManual">Apply</button>
              </div>
            </div>
          </div>

          <div v-if="active_tab === 'auto'" class="auto-tab">
            <div v-for="[name, desc] in auto_methods" :key="'auto' + name" class="auto-row">
              <button class="ph-btn ph-btn-xs auto-btn" @click="apply_auto(name)" :disabled="goal === -1">{{ name }}</button>
              <span class="auto-desc">{{ desc }}</span>
            </div>
            <div v-if="auto_methods.length === 0" class="suggest-empty">No automatic methods available.</div>
          </div>
        </div>
      </div>

      <div v-if="inlineHistory && historyOpen" class="proof-history-rail">
        <ProofHistory
          :history="history"
          :history-idx="index"
          :open-goals="open_goals"
          :selected-goal-sid="selected_goal_sid"
          @goto-step="gotoStep"
          @select-goal="selectGoalBySid"
        />
      </div>
    </div>

    <div class="proof-footer">
      <span class="proof-status">{{ status_text }}</span>
      <button class="ph-btn ph-btn-sm ph-btn-success" @click="emit_save">Save Proof</button>
    </div>
  </div>
</template>

<script setup>
import { ref, computed, nextTick, onMounted, onBeforeUnmount } from 'vue'
import api from '../../api'
import ProofLine from './ProofLine.vue'
import ProofHistory from './ProofHistory.vue'
import {
  trustOverride, knownOracles,
  setKnownOracles, setEffectiveTrust,
  currentTrust, isAdmitted, toggleOracle, resetTrust, withTrust,
} from '../../api/trust'

const props = defineProps({
  theory_name: String,
  thm_name: String,
  item_index: { type: Number, default: -1 },
  item_status: { type: String, default: '' },
  vars: { type: Object, default: () => ({}) },
  prop: { type: [Array, Object, String], default: '' },
  old_steps: { type: Array, default: () => [] },
  inlineHistory: { type: Boolean, default: false },
  showEditSwitch: { type: Boolean, default: false },
  editor: Object,
})

const emit = defineEmits(['set-message', 'query', 'set-context', 'set-status', 'set-proof', 'save-steps', 'close-prove', 'switch-edit'])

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
const searching = ref(false)
const active_tab = ref('suggest')
const manual_method = ref('')
const manual_params = ref({})
const theorem_results = ref([])
const show_trust = ref(false)
const trust_report = ref(null)
const trust_error = ref('')
const status_text = ref('')
const historyOpen = ref(true)

const trustWrapRef = ref(null)
const proofLinesScrollRef = ref(null)

let gotoSeq = 0
let searchSeq = 0

const trust_names = computed(() => currentTrust() ?? knownOracles.value)
const trust_is_default = computed(() => trustOverride.value === null)
const trust_summary = computed(() => trust_names.value.length + '/' + knownOracles.value.length)
const statusIcon = (s) => ({ VALID: '✓', STEP_FAILED: '✗', DEP_FAILED: '⚠', PENDING: '⏳', UNPROVED: '○', AXIOM: '□', DIRTY: '•' }[s] || '')

const factsSet = computed(() => new Set(facts.value))
const selected_goal_sid = computed(() => (goal.value !== -1 && proof.value?.[goal.value]) ? proof.value[goal.value].sid : null)

const check_trust = async () => {
  trust_error.value = ''
  trust_report.value = null
  try {
    const res = await api.post('/v2/trust-report', withTrust({
      theory_name: props.theory_name, thm_name: props.thm_name,
      vars: props.vars, prop: props.prop, steps: payloadSteps(), index: index.value,
    }))
    if (res.data.error) trust_error.value = res.data.error.err_str || String(res.data.error)
    else { trust_report.value = res.data; setEffectiveTrust(res.data.trust) }
  } catch (e) { trust_error.value = 'trust report failed' }
}

// Strip display-only new_items annotations from /api/v2/* requests; keep them in steps.value for .pyhol save.
const payloadSteps = () => steps.value.map(({ new_items, ...rest }) => rest)

const listFieldsFor = (mn) => new Set(method_meta.value[mn]?.list_params || method_list_params.value[mn] || [])
const paramsFor = (mn) => {
  const m = method_meta.value[mn]
  if (m && Array.isArray(m.params)) return m.params
  const lp = listFieldsFor(mn)
  return (method_sig.value[mn] || []).map(p => ({
    name: p,
    kind: p === 'theorem' ? 'theorem' : (lp.has(p) ? 'list' : (p === 'sym' ? 'bool' : 'text')),
    optional: p === 'sym',
  }))
}
const directionsFor = (mn) => method_meta.value[mn]?.directions || method_direction.value[mn] || ['backward']
const isFactRewrite = (r) => r.method_name === 'rewrite' && r.target === 'fact'
const isGoalRewrite = (r) => r.method_name === 'rewrite' && r.target !== 'fact'

const manual_param_specs = computed(() => !manual_method.value ? [] : paramsFor(manual_method.value).filter(spec =>
  !((spec.mode === 'goal' && goal.value === -1) || (spec.mode === 'fact' && goal.value !== -1))
))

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
  if (goal.value !== -1) return dirs.includes('backward') || dirs.includes('direct')
  if (facts.value.length > 0 && dirs.includes('forward')) return true
  return dirs.includes('direct') && open_goals.value.length > 0
})

const manual_groups = computed(() => {
  const names = (Object.keys(method_meta.value).length ? Object.keys(method_meta.value) : Object.keys(method_sig.value)).sort()
  const groups = { forward: [], backward: [], direct: [] }
  for (const n of names) {
    const d = directionsFor(n)
    if (d.includes('forward')) groups.forward.push(n)
    if (d.includes('backward')) groups.backward.push(n)
    if (d.includes('direct')) groups.direct.push(n)
  }
  return groups
})

const auto_methods = computed(() => Object.keys(method_meta.value).sort()
  .filter(n => method_meta.value[n]?.is_auto)
  .map(n => [n, method_meta.value[n].description || '']))

const derive_suggestions = computed(() => goal.value !== -1 ? [] : search_res.value.filter(r => !r.fuzzy && !isFactRewrite(r)))
const rewrite_suggestions = computed(() => goal.value !== -1
  ? search_res.value.filter(r => !r.fuzzy && isGoalRewrite(r))
  : search_res.value.filter(r => !r.fuzzy && isFactRewrite(r)))
const backward_suggestions = computed(() => goal.value === -1 ? [] : search_res.value.filter(r => !r.fuzzy && !isGoalRewrite(r)))
const suggestCount = computed(() => derive_suggestions.value.length + rewrite_suggestions.value.length + backward_suggestions.value.length)

const fuzzy_suggestions = computed(() => {
  const groups = new Map()
  for (const r of fuzzy_res.value) {
    if (!r.fuzzy) continue
    const key = r.method_name + '::' + (r.theorem || '')
    if (!groups.has(key)) groups.set(key, { method_name: r.method_name, theorem: r.theorem || r.method_name, _thm: r._thm, matches: [] })
    groups.get(key).matches.push(r)
  }
  return Array.from(groups.values())
})

const formatDisplay = (d) => !d ? '' : typeof d === 'string' ? d : Array.isArray(d) ? d.map(formatDisplay).join('') : (d.text || '')
const formatProp = computed(() => {
  if (!props.prop) return ''
  if (typeof props.prop === 'string') return props.prop
  if (Array.isArray(props.prop)) return props.prop.map(x => typeof x === 'string' ? x : (x?.text || '')).join(' ')
  return String(props.prop)
})
const formatProofLine = (line) => {
  if (!line) return ''
  if (line.th_hl) return formatDisplay(line.th_hl)
  if (Array.isArray(line.th)) return line.th.map(x => typeof x === 'string' ? x : (x?.text || '')).join(' ')
  return line.th ? String(line.th) : ''
}

const can_depend_on = (aId, bId) => {
  const A = (aId || '').split('.').map(Number)
  const B = (bId || '').split('.').map(Number)
  if (!A.length || !B.length) return true
  if (B.length > A.length) return false
  if (A.slice(0, B.length - 1).join('.') !== B.slice(0, B.length - 1).join('.')) return false
  return B[B.length - 1] < A[A.length - 1]
}

const can_select = (idx) => {
  const lines = proof.value
  const line = lines?.[idx]
  if (!line || goal.value === idx) return false
  if (goal.value !== -1) return can_depend_on(lines[goal.value].id, line.id)
  if (facts.value.length > 0) return can_depend_on(line.id, lines[facts.value[0]].id)
  return true
}

// Precompute selectability once per goal/fact change so v-memo skips untouched proof lines.
const selectableFlags = computed(() => {
  const lines = proof.value
  if (!lines) return []
  const gIdx = goal.value
  const f0 = facts.value[0]
  if (gIdx === -1 && f0 === undefined) return lines.map(() => true)
  const targetId = gIdx !== -1 ? lines[gIdx]?.id : lines[f0]?.id
  return lines.map((line, idx) => {
    if (!line || idx === gIdx) return false
    return gIdx !== -1 ? can_depend_on(targetId, line.id) : can_depend_on(line.id, targetId)
  })
})

const mark_fact = (line_no) => {
  const line = proof.value?.[line_no]
  if (!line || line.is_goal) return
  const i = facts.value.indexOf(line_no)
  if (i !== -1) facts.value.splice(i, 1)
  else if (goal.value === line_no) { goal.value = -1; facts.value = [line_no] }
  else if (can_select(line_no)) facts.value.push(line_no)
  else return
  match_thm()
}

const mark_goal = (line_no) => {
  const line = proof.value?.[line_no]
  if (!line || !line.is_goal) return
  goal.value = goal.value === line_no ? -1 : line_no
  facts.value = []
  match_thm()
}

const selectGoalBySid = async (sid) => {
  if (!proof.value) return
  const idx = proof.value.findIndex(l => l.is_goal && l.sid === sid)
  if (idx === -1) return
  goal.value = idx
  facts.value = []
  match_thm()
  await nextTick()
  const el = proofLinesScrollRef.value?.querySelector(`[data-proof-idx="${idx}"]`)
  if (el && el.scrollIntoView) el.scrollIntoView({ block: 'nearest' })
}

const current_state = (allowDirect = false) => {
  if (goal.value === -1 && facts.value.length === 0 && !(allowDirect && open_goals.value.length > 0)) return undefined
  return withTrust({
    theory_name: props.theory_name, thm_name: props.thm_name, vars: props.vars, prop: props.prop,
    steps: payloadSteps(), index: index.value,
    step: { goal: goal.value !== -1 ? proof.value[goal.value].sid : null, facts: facts.value.map(i => proof.value[i].sid) },
  })
}

const match_thm = async () => {
  const seq = ++searchSeq
  const input = current_state(false)
  if (!input) {
    searching.value = false
    search_res.value = []; fuzzy_res.value = []
    emit('set-context', { ctxt: {}, history: history.value, history_idx: index.value, open_goals: open_goals.value })
    return
  }
  searching.value = true
  try {
    const endpoint = goal.value !== -1 ? '/v2/backward-search' : '/v2/forward-search'
    const res = await api.post(endpoint, { ...input, goal: input.step.goal, facts: input.step.facts })
    if (seq !== searchSeq) return
    search_res.value = res.data.results || []
    fuzzy_res.value = res.data.fuzzy || []
    emit('set-context', { ctxt: res.data.ctxt || {}, history: history.value, history_idx: index.value, open_goals: open_goals.value })
  } catch (e) {
    if (seq !== searchSeq) return
    search_res.value = []; fuzzy_res.value = []
  } finally {
    if (seq === searchSeq) searching.value = false
  }
}

const applyState = (state) => {
  num_gaps.value = state.num_gaps
  method_sig.value = state.method_sig || {}
  method_list_params.value = state.method_list_params || {}
  method_direction.value = state.method_direction || {}
  method_meta.value = state.method_meta || {}
  setKnownOracles(state.known_oracles)
  setEffectiveTrust(state.trust)
  proof.value = state.proof
  open_goals.value = state.open_goals || []
}

const apply_suggestion = (res) => {
  const args = {}
  for (const k of ['theorem', 'sym', 'var', 'facts', 'target', 'source']) if (res[k]) args[k] = res[k]
  const desc = { thm: res._thm || '', result: '' }
  if (res._goal) desc.result = '⇒ ' + (res._goal.length === 0 ? 'closes' : res._goal.length + ' subgoals')
  else if (res._fact) desc.result = '⇒ ' + (Array.isArray(res._fact) ? res._fact.join(' ') : res._fact)
  if (res._needs_params) desc.needs = res._needs_params.map(p => p.replace(/^param_/, ''))
  if (desc.thm || desc.result || desc.needs) args._desc = desc
  apply_method(res.method_name, args, { fromSuggestion: true })
}

const apply_method = async (method_name, args = {}, opts = {}) => {
  const dirs = directionsFor(method_name)
  const input = current_state(dirs.includes('direct'))
  if (!input) { emit('set-message', { type: 'error', data: 'No goal or fact selected: click a line first' }); return }
  input.step.method_name = method_name
  if (goal.value !== -1 && args.goal != null) input.step.goal = args.goal
  if (args.facts !== undefined) input.step.facts = args.facts

  const specs = paramsFor(method_name)
  for (const [k, v] of Object.entries(args)) if (k !== '_desc' && k !== 'goal' && k !== 'facts' && v !== undefined && v !== '') input.step[k] = v

  const missing = []
  for (const spec of specs) {
    const val = input.step[spec.name]
    if (val !== undefined && val !== '') continue
    if (spec.default !== undefined && opts.fromSuggestion) continue
    const optNow = spec.optional || (spec.optional_with_facts && input.step.facts?.length > 0)
    if (!optNow && !opts.fromSuggestion) missing.push(spec.name)
    else if (spec.default !== undefined && !(spec.name in input.step)) input.step[spec.name] = spec.default
  }
  for (const spec of specs) if (input.step[spec.name] === '') delete input.step[spec.name]

  if (missing.length > 0) {
    const q = await new Promise((resolve, reject) => emit('query', {
      title: 'Parameters for ' + method_name, fields: missing, list_fields: [...listFieldsFor(method_name)], resolve, reject,
    }))
    if (!q) return
    for (const k in q) if (q[k] !== '') input.step[k] = q[k]
  }
  await apply_method_ajax(input, args._desc)
}

const apply_manual_method = async () => {
  if (!manual_method.value) return
  const args = {}
  for (const [k, v] of Object.entries(manual_params.value)) if (v !== undefined && v !== '') args[k] = v
  const dirs = directionsFor(manual_method.value)
  if (dirs.includes('backward') && dirs.includes('forward') && goal.value === -1) args.target = 'fact'
  await apply_method(manual_method.value, args)
  resetManualParams()
}

const apply_auto = (method_name) => apply_method(method_name, {})

const apply_method_ajax = async (input, desc = null) => {
  emit('set-status', { status: 'Running' })
  status_text.value = 'Applying...'
  try {
    const result = await api.post('/v2/apply-method', input)
    if ('query' in result.data) {
      status_text.value = ''
      let qTitle = 'Parameters for ' + input.step.method_name + (input.step.theorem ? ': ' + input.step.theorem : '')
      const displayToRaw = {}
      const fields = (result.data.query || []).map(raw => {
        const d = raw.startsWith('param_') ? raw.slice(6) : raw
        displayToRaw[d] = raw
        return d
      })
      const hints = {}
      for (const [k, v] of Object.entries(result.data.query_hints || {})) hints[k.startsWith('param_') ? k.slice(6) : k] = v
      const q = await new Promise((resolve, reject) => emit('query', {
        title: qTitle, desc, fields, list_fields: [...listFieldsFor(input.step.method_name)], hints, resolve, reject,
      }))
      if (q) {
        for (const d in q) input.step[displayToRaw[d] || d] = q[d]
        await apply_method_ajax(input, desc)
      }
    } else if ('error' in result.data) {
      status_text.value = ''
      emit('set-message', { type: 'error', data: result.data.error.err_type + ': ' + result.data.error.err_str })
    } else {
      if (result.data.new_items) {
        input.step.new_ids = result.data.new_items.map(ni => ni.sid)
        input.step.new_items = result.data.new_items
      }
      if (input.step.facts && input.step.facts.length === 0) delete input.step.facts
      steps.value = steps.value.slice(0, index.value)
      steps.value.push(input.step)

      // Apply the returned state directly instead of firing a second init-saved-proof replay.
      if (result.data.state && result.data.history_entry) {
        history.value = history.value.slice(0, index.value)
        history.value.push(result.data.history_entry)
        index.value = steps.value.length
        applyState(result.data.state)
        emit('set-context', { ctxt: {}, history: history.value, history_idx: index.value, open_goals: open_goals.value })
        facts.value = []
        goal.value = proof.value ? proof.value.findIndex(l => l.is_goal) : -1
        if (typeof result.data.apply_time === 'number') {
          status_text.value = `Applied in ${(result.data.apply_time * 1000).toFixed(0)} ms`
        } else {
          status_text.value = ''
        }
        match_thm()
      } else {
        await gotoStep(index.value + 1, false, true)
      }
    }
  } catch (e) {
    status_text.value = ''
    emit('set-message', { type: 'error', data: 'Error applying method' })
  }
}

const search_theorems = async (pattern) => {
  if (!pattern || pattern.length < 2) { theorem_results.value = []; return }
  try {
    const res = await api.post('/theorem-search', { theory_name: props.theory_name, thm_name: props.thm_name, pattern })
    theorem_results.value = res.data.results || []
  } catch (e) { theorem_results.value = [] }
}

const gotoStep = async (new_index, set_selected, update_history = false) => {
  const seq = ++gotoSeq
  const clamped = Math.max(0, Math.min(new_index, steps.value.length))
  index.value = clamped
  status_text.value = 'Replaying...'
  try {
    const response = await api.post('/v2/init-saved-proof', withTrust({
      theory_name: props.theory_name, thm_name: props.thm_name, vars: props.vars, prop: props.prop,
      steps: payloadSteps(), index: clamped,
    }))
    if (seq !== gotoSeq) return
    if (response.data.error) {
      status_text.value = ''
      emit('set-message', { type: 'error', data: response.data.error })
      return
    }
    if (update_history) history.value = response.data.history || []
    applyState(response.data.state)
    emit('set-context', { ctxt: {}, history: history.value, history_idx: index.value, open_goals: open_goals.value })
    facts.value = []
    if (index.value >= history.value.length) {
      goal.value = proof.value ? proof.value.findIndex(l => l.is_goal) : -1
    } else {
      goal.value = get_line_no_from_sid(history.value[index.value].goal)
      for (const fid of history.value[index.value].facts || []) {
        const no = get_line_no_from_sid(fid)
        if (no !== -1 && !proof.value[no]?.is_goal && can_select(no)) facts.value.push(no)
      }
    }
    if (typeof response.data.load_time === 'number') {
      status_text.value = `Step ${index.value}/${history.value.length} (${(response.data.load_time * 1000).toFixed(0)} ms)`
    } else {
      status_text.value = ''
    }
    match_thm()
  } catch (e) {
    if (seq !== gotoSeq) return
    status_text.value = ''
    emit('set-message', { type: 'error', data: 'Error loading proof state' })
  }
}

const get_line_no_from_sid = (id) => proof.value ? proof.value.findIndex(l => l.sid === id) : -1
const step_backward = () => { if (index.value > 0) gotoStep(index.value - 1) }
const step_forward = () => { if (index.value < history.value.length) gotoStep(index.value + 1) }
const emit_save = () => emit('save-steps', JSON.parse(JSON.stringify(steps.value)))
const init_proof = async () => {
  steps.value = props.old_steps?.length ? JSON.parse(JSON.stringify(props.old_steps)) : []
  if (!steps.value.length) history.value = []
  await gotoStep(steps.value.length, false, true)
}

const onDocClick = (e) => {
  if (show_trust.value && trustWrapRef.value && !trustWrapRef.value.contains(e.target)) {
    show_trust.value = false
  }
}

onMounted(() => {
  document.addEventListener('click', onDocClick)
  if (props.prop) init_proof()
})
onBeforeUnmount(() => document.removeEventListener('click', onDocClick))
defineExpose({ apply_method, gotoStep, step_backward, step_forward, proof, num_gaps, steps, init_proof })
</script>

<style scoped>
.proof-area { display: flex; flex-direction: column; height: 100%; overflow: hidden; background: var(--ph-surface); }
.proof-header {
  display: flex; align-items: center; gap: 8px; padding: 7px 12px;
  background: var(--ph-surface-2); border-bottom: 1px solid var(--ph-border); flex-shrink: 0;
}
.proof-idx { font-family: var(--ph-font-mono); font-size: 11px; color: var(--ph-ink-subtle); flex-shrink: 0; }
.proof-kind { font-family: var(--ph-font-mono); font-size: 11px; font-weight: 700; color: var(--ph-kw); flex-shrink: 0; }
.proof-thm-name { font-family: var(--ph-font-mono); font-weight: 700; font-size: 13px; color: var(--ph-ink); flex-shrink: 0; }
.proof-st { font-size: 12px; font-weight: 700; flex-shrink: 0; }
.pst-valid { color: var(--ph-ok); }
.pst-step_failed { color: var(--ph-err); }
.pst-dep_failed, .pst-dirty { color: var(--ph-warn); }
.pst-unproved, .pst-pending { color: var(--ph-ink-subtle); }
.proof-thm-prop { font-family: var(--ph-font-mono); font-size: 12px; color: var(--ph-ink-muted); flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.proof-gaps { font-size: 11px; font-weight: 600; flex-shrink: 0; }
.proof-gaps.ok { color: var(--ph-ok); }
.proof-gaps.open { color: var(--ph-err); }
.ph-btn-active { background: var(--ph-accent-soft); border-color: var(--ph-accent); color: var(--ph-accent); }

/* Floating Oracles popover (never steals vertical space from proof lines) */
.trust-wrap { position: relative; flex-shrink: 0; }
.trust-panel {
  position: absolute; top: calc(100% + 5px); right: 0; width: 340px; max-width: calc(100vw - 36px); z-index: 40;
  border: 1px solid var(--ph-border-strong); border-radius: 6px;
  background: var(--ph-warn-bg); padding: 9px 11px; font-size: 12px;
  box-shadow: 0 8px 22px rgba(15, 23, 42, 0.14);
}
.trust-row { display: flex; align-items: center; gap: 6px; }
.trust-title { font-weight: 600; color: var(--ph-warn); }
.trust-hint { color: var(--ph-ink-muted); font-size: 11px; }
.trust-btns { margin-left: auto; display: flex; gap: 4px; }
.trust-items { display: flex; flex-wrap: wrap; gap: 4px 12px; margin: 7px 0 3px; font-family: var(--ph-font-mono); font-size: 11.5px; color: var(--ph-ink-subtle); }
.trust-items .admitted { color: var(--ph-ink); }
.trust-report { color: var(--ph-ok); font-size: 11px; margin-top: 4px; }
.trust-error { color: var(--ph-err); font-size: 11px; margin-top: 4px; }

/* Main split: proof lines + action dock on the left, collapsible History rail on the right */
.proof-body-split { flex: 1; display: flex; min-height: 0; overflow: hidden; }
.proof-main-col { flex: 1; display: flex; flex-direction: column; min-width: 0; min-height: 0; overflow: hidden; }
.proof-history-rail { flex: 0 0 230px; border-left: 1px solid var(--ph-border); min-height: 0; overflow: hidden; }
@media (min-width: 1200px) { .proof-history-rail { flex-basis: 280px; } }
@media (max-width: 720px) {
  .proof-body-split { flex-direction: column; }
  .proof-history-rail { flex: 0 0 180px; border-left: none; border-top: 1px solid var(--ph-border); }
}

.proof-lines-scroll { flex: 1; overflow: auto; padding: 6px 0; min-height: 0; }
/* Size to widest line so long proof lines trigger a horizontal scrollbar instead of clipping. */
.proof-lines { font-family: var(--ph-font-mono); width: max-content; min-width: 100%; padding: 0 20px 0 12px; }
.proof-line-row { padding: 1px 4px; border-radius: 4px; }
.proof-line-row.line-goal { background: #fff5f5; }
.proof-line-row.line-fact { background: #fffbeb; }
.proof-loading { padding: 20px; color: var(--ph-ink-muted); }

.selection-bar {
  display: flex; align-items: center; gap: 8px; padding: 5px 12px;
  border-top: 1px solid var(--ph-border); border-bottom: 1px solid var(--ph-border);
  background: var(--ph-surface-2); font-size: 12px; flex-shrink: 0; flex-wrap: wrap;
}
.sel-goal { color: var(--ph-err); font-family: var(--ph-font-mono); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; max-width: 68%; }
.sel-none { color: var(--ph-ink-subtle); }
.sel-facts { color: var(--ph-warn); }
.sel-fact { cursor: pointer; margin-left: 4px; font-family: var(--ph-font-mono); }
.sel-searching { margin-left: auto; font-size: 11px; color: var(--ph-ink-subtle); }

.tab-bar { display: flex; border-bottom: 1px solid var(--ph-border); flex-shrink: 0; padding: 0 8px; background: var(--ph-surface); }
.tab-btn { padding: 5px 12px; border: none; background: none; cursor: pointer; font-size: 12.5px; color: var(--ph-ink-muted); border-bottom: 2px solid transparent; }
.tab-btn.active { color: var(--ph-accent); border-bottom-color: var(--ph-accent); font-weight: 600; }
.tab-count { margin-left: 5px; font-family: var(--ph-font-mono); font-size: 10.5px; color: var(--ph-ink-subtle); }
.tab-content { flex-shrink: 0; height: 175px; max-height: 40%; overflow-y: auto; padding: 8px 12px; background: var(--ph-surface-2); }
.tab-content.tab-compact { height: auto; min-height: 40px; }

.suggest-group { margin-bottom: 8px; }
.suggest-group-title { font-size: 11px; font-weight: 600; color: var(--ph-ink-muted); margin-bottom: 3px; cursor: pointer; }
.suggest-item {
  display: flex; align-items: baseline; flex-wrap: wrap; gap: 4px 6px; padding: 3px 7px; cursor: pointer; border-radius: 4px; font-size: 12px;
}
.suggest-item:hover { background: var(--ph-accent-soft); }
.suggest-dir { font-weight: 700; min-width: 14px; color: var(--ph-kw); }
.suggest-method { font-family: var(--ph-font-mono); color: var(--ph-accent); flex-shrink: 0; }
.suggest-thm { font-family: var(--ph-font-mono); color: var(--ph-ink-muted); font-size: 11px; }
.suggest-result { font-family: var(--ph-font-mono); color: var(--ph-ink); }
.suggest-needs { color: var(--ph-warn); font-size: 11px; }
.suggest-nopreview, .suggest-empty { color: var(--ph-ink-subtle); font-size: 12px; }
.fuzzy-item {
  margin: 4px 0 6px 6px; border-left: 2px solid var(--ph-border-strong); padding-left: 6px;
}
.fuzzy-head, .fuzzy-match { display: flex; align-items: baseline; gap: 6px; font-size: 12px; }
.fuzzy-match { padding: 2px 6px; cursor: pointer; border-radius: 3px; font-size: 11.5px; }
.fuzzy-match:hover { background: var(--ph-warn-bg); }
.fuzzy-facts { font-family: var(--ph-font-mono); color: var(--ph-warn); }

.manual-row, .param-row { display: flex; align-items: center; gap: 6px; margin-bottom: 6px; }
.manual-lbl, .param-label { font-size: 12px; color: var(--ph-ink-2); min-width: 68px; flex-shrink: 0; }
.method-select { flex: 1; padding: 3px 6px; font-size: 12.5px; }
.manual-apply-row { display: flex; justify-content: flex-end; }
.param-opt { color: var(--ph-ink-subtle); }
.param-input-wrap { position: relative; flex: 1; min-width: 0; }
.param-input { padding: 3px 7px; font-size: 12.5px; }
.theorem-dropdown { position: absolute; top: 100%; left: 0; right: 0; z-index: 100; background: var(--ph-surface); border: 1px solid var(--ph-border); border-radius: 5px; max-height: 180px; overflow-y: auto; box-shadow: 0 4px 12px rgba(0,0,0,0.08); }
.theorem-item { padding: 4px 8px; cursor: pointer; font-size: 11.5px; display: flex; gap: 8px; }
.theorem-item:hover { background: var(--ph-accent-soft); }
.th-name { font-family: var(--ph-font-mono); color: var(--ph-accent); flex-shrink: 0; }
.th-prop { font-family: var(--ph-font-mono); color: var(--ph-ink-muted); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }

.auto-tab { display: flex; flex-wrap: wrap; gap: 6px 14px; }
.auto-row { display: flex; align-items: center; gap: 6px; min-width: 220px; }
.auto-desc { font-size: 11.5px; color: var(--ph-ink-muted); }

.proof-footer {
  display: flex; align-items: center; justify-content: space-between;
  padding: 6px 12px; border-top: 1px solid var(--ph-border); background: var(--ph-surface); flex-shrink: 0;
}
.proof-status { font-family: var(--ph-font-mono); font-size: 11px; color: var(--ph-ink-muted); }
</style>
