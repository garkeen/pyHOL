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
        <button class="ph-btn ph-btn-xs" :class="{ 'ph-btn-active': show_trust }" @click.stop="show_trust = !show_trust" title="Computation oracles admitted this session">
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
      <button class="ph-btn ph-btn-xs ph-btn-ghost ph-btn-icon" @click="emit('close-prove')" title="Back" aria-label="Back">
        <svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M9 14 4 9l5-5"/><path d="M4 9h10.5a5.5 5.5 0 0 1 0 11H11"/></svg>
      </button>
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
          <button class="tab-btn" :class="{ active: active_tab === 'methods' }" @click="active_tab = 'methods'">
            Methods
          </button>
          <button class="tab-btn" :class="{ active: active_tab === 'suggest' }" @click="active_tab = 'suggest'">
            Suggest<span v-if="suggestCount > 0" class="tab-count">{{ suggestCount }}</span>
          </button>
        </div>

        <div ref="tabContentRef" class="tab-content" :class="{ 'tab-compact': isDockCompact, 'tab-picker-open': loc_picker_open }">
          <!-- Unified flat chip palette (ordered by backend method_meta.priority) -->
          <div v-if="active_tab === 'methods'" class="palette-tab">
            <div v-if="isDockCompact" class="suggest-empty">
              Proof complete (0 open goals) — click a line to derive facts, or step back in History.
            </div>
            <template v-else>
              <div v-if="recent_visible.length > 0" class="palette-row palette-recent">
                <span class="palette-lbl">Recent</span>
                <div class="palette-chips">
                  <button
                    v-for="name in recent_visible"
                    :key="'rec-' + name"
                    type="button"
                    class="method-chip"
                    :class="{
                      'chip-auto': isAutoMethod(name),
                      'chip-active': active_method === name,
                    }"
                    :disabled="!isAnyDirEnabled(name)"
                    :title="chipTitle(name)"
                    @click="clickMethodChip(name, preferredDirFor(name))"
                  >{{ name }}<span v-if="hasPrimaryParams(name, preferredDirFor(name))" class="chip-dots">…</span></button>
                </div>
              </div>

              <div v-for="grp in palette_groups" :key="grp.key" class="palette-row">
                <span class="palette-lbl" :class="{ 'palette-lbl-dim': !isGroupContextActive(grp.key) }">{{ grp.label }}</span>
                <div class="palette-chips">
                  <button
                    v-for="name in grp.names"
                    :key="grp.key + '-' + name"
                    type="button"
                    class="method-chip"
                    :class="{
                      'chip-auto': grp.key === 'auto',
                      'chip-active': active_method === name && active_dir === grp.key,
                    }"
                    :disabled="!isMethodEnabled(name, grp.key)"
                    :title="chipTitle(name)"
                    @click="clickMethodChip(name, grp.key)"
                  >{{ name }}<span v-if="hasPrimaryParams(name, grp.key)" class="chip-dots">…</span></button>
                </div>
              </div>

              <!-- Inline parameter bar (replaces dropdown + Apply and modal for common steps) -->
              <div v-if="active_method" ref="inlineBarRef" class="inline-bar" @keydown.esc.stop="onInlineEsc">
                <div class="inline-bar-row">
                  <span class="inline-method">{{ active_method }}</span>

                  <template v-for="spec in active_primary_specs" :key="spec.name">
                    <label v-if="spec.kind === 'bool'" class="inline-bool">
                      <input
                        type="checkbox"
                        :checked="inline_params[spec.name] === 'true'"
                        @change="inline_params[spec.name] = $event.target.checked ? 'true' : 'false'"
                      />
                      <span>{{ spec.name }}</span>
                    </label>
                    <div v-else class="param-input-wrap">
                      <input
                        :ref="el => setInlineInputRef(spec.name, el)"
                        v-model="inline_params[spec.name]"
                        class="ph-input param-input"
                        :placeholder="specPlaceholder(spec)"
                        @focus="spec.kind === 'theorem' ? (active_thm_field = spec.name) : null"
                        @input="spec.kind === 'theorem' ? search_theorems(inline_params[spec.name], spec.name) : null"
                        @keydown="onInlineInputKey($event, spec)"
                      />
                      <div v-if="spec.kind === 'theorem' && active_thm_field === spec.name && theorem_results.length > 0" class="theorem-dropdown">
                        <div
                          v-for="(tr, ti) in theorem_results"
                          :key="tr.name"
                          :data-thm-idx="ti"
                          class="theorem-item"
                          :class="{ 'theorem-item-active': ti === active_thm_idx }"
                          @mouseenter="active_thm_idx = ti"
                          @mousedown.prevent="pickTheorem(spec.name, tr.name)"
                        >
                          <span class="th-name">{{ tr.name }}</span>
                          <span class="th-prop">{{ tr.prop }}</span>
                        </div>
                      </div>
                    </div>
                  </template>

                  <button
                    v-if="active_method === 'rewrite' && loc_target"
                    type="button"
                    class="ph-btn ph-btn-xs"
                    :class="{ 'ph-btn-active': loc_picker_open }"
                    title="Pick a subterm location (on-demand AST for the target line only)"
                    @click="toggleLocPicker"
                  >{{ loc_picker_open ? 'Hide loc' : 'Pick loc' }}</button>

                  <button
                    v-if="active_adv_specs.length > 0"
                    type="button"
                    class="ph-btn ph-btn-xs"
                    :class="{ 'ph-btn-active': show_adv_params }"
                    @click="show_adv_params = !show_adv_params"
                  >{{ show_adv_params ? '− opt' : '+ ' + active_adv_specs.map(s => s.name).join('/') }}</button>

                  <button
                    type="button"
                    class="ph-btn ph-btn-xs ph-btn-primary"
                    :disabled="!canSubmitInline"
                    @click="submitInlineMethod"
                  >{{ inlineSubmitLabel }}</button>
                  <button
                    type="button"
                    class="ph-btn ph-btn-xs ph-btn-ghost"
                    title="Cancel (Esc)"
                    @click="closeInlineBar"
                  >Esc</button>
                </div>

                <SubtermPicker
                  v-if="loc_picker_open && loc_target"
                  v-model="inline_params.loc"
                  :ast="loc_ast_data ? loc_ast_data.ast : null"
                  :node-count="loc_ast_data ? loc_ast_data.node_count : 0"
                  :truncated="Boolean(loc_ast_data && loc_ast_data.truncated)"
                  :loading="loc_ast_loading"
                  :error="loc_ast_error"
                  :target-sid="loc_target.sid"
                  :target-label="loc_target.label"
                  :request-payload="loc_request_payload"
                  @pick-rule="applyPickedRule"
                  @close="loc_picker_open = false"
                />

                <div v-if="show_adv_params && active_adv_specs.length > 0" class="inline-adv-row">
                  <div v-for="spec in active_adv_specs" :key="'adv-' + spec.name" class="param-row">
                    <label class="param-label">{{ spec.name }}<span class="param-opt">?</span>:</label>
                    <div class="param-input-wrap">
                      <input
                        v-model="inline_params[spec.name]"
                        class="ph-input param-input"
                        :placeholder="specPlaceholder(spec)"
                        @focus="spec.kind === 'theorem' ? (active_thm_field = spec.name) : null"
                        @input="spec.kind === 'theorem' ? search_theorems(inline_params[spec.name], spec.name) : null"
                        @keydown="onInlineInputKey($event, spec)"
                      />
                      <div v-if="spec.kind === 'theorem' && active_thm_field === spec.name && theorem_results.length > 0" class="theorem-dropdown">
                        <div
                          v-for="(tr, ti) in theorem_results"
                          :key="tr.name"
                          :data-thm-idx="ti"
                          class="theorem-item"
                          :class="{ 'theorem-item-active': ti === active_thm_idx }"
                          @mouseenter="active_thm_idx = ti"
                          @mousedown.prevent="pickTheorem(spec.name, tr.name)"
                        >
                          <span class="th-name">{{ tr.name }}</span>
                          <span class="th-prop">{{ tr.prop }}</span>
                        </div>
                      </div>
                    </div>
                  </div>
                </div>
              </div>
            </template>
          </div>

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
      <div class="proof-footer-left">
        <span class="proof-status">{{ status_text }}</span>
        <span class="proof-shortcuts" title="Keyboard shortcuts">Ctrl+Z/Y step · Alt+←/→ · Ctrl+S save · Esc</span>
      </div>
      <button class="ph-btn ph-btn-sm ph-btn-success" @click="emit_save">Save Proof</button>
    </div>
  </div>
</template>

<script setup>
import { ref, computed, watch, nextTick, onMounted, onBeforeUnmount } from 'vue'
import api from '../../api'
import ProofLine from './ProofLine.vue'
import ProofHistory from './ProofHistory.vue'
import SubtermPicker from './SubtermPicker.vue'
import {
  trustOverride, knownOracles,
  setKnownOracles, setEffectiveTrust,
  currentTrust, isAdmitted, toggleOracle, resetTrust, withTrust,
} from '../../api/trust'

const RECENT_KEY = 'pyhol_recent_methods'
const MAX_RECENT = 6

const loadRecent = () => {
  try {
    const raw = localStorage.getItem(RECENT_KEY)
    const arr = raw ? JSON.parse(raw) : []
    return Array.isArray(arr) ? arr.filter(x => typeof x === 'string').slice(0, MAX_RECENT) : []
  } catch (e) {
    return []
  }
}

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
const active_tab = ref('methods')
const recent_methods = ref(loadRecent())
const active_method = ref('')
const active_dir = ref('')
const inline_params = ref({})
const show_adv_params = ref(false)
const loc_picker_open = ref(false)
const loc_ast_data = ref(null)
const loc_ast_loading = ref(false)
const loc_ast_error = ref('')
const theorem_results = ref([])
const active_thm_field = ref('')
const active_thm_idx = ref(-1)
const show_trust = ref(false)
const trust_report = ref(null)
const trust_error = ref('')
const status_text = ref('')
const historyOpen = ref(true)

const trustWrapRef = ref(null)
const proofLinesScrollRef = ref(null)
const inlineBarRef = ref(null)
const tabContentRef = ref(null)
const inlineInputEls = new Map()

const setInlineInputRef = (name, el) => {
  if (el) inlineInputEls.set(name, el)
  else inlineInputEls.delete(name)
}

let gotoSeq = 0
let searchSeq = 0
let thmSeq = 0
let locAstSeq = 0

const trust_names = computed(() => currentTrust() ?? knownOracles.value)
const trust_is_default = computed(() => trustOverride.value === null)
const trust_summary = computed(() => trust_names.value.length + '/' + knownOracles.value.length)
const statusIcon = (s) => ({ VALID: '✓', STEP_FAILED: '✗', DEP_FAILED: '⚠', PENDING: '⏳', UNPROVED: '○', AXIOM: '□', DIRTY: '•' }[s] || '')

const factsSet = computed(() => new Set(facts.value))
const selected_goal_sid = computed(() => (goal.value !== -1 && proof.value?.[goal.value]) ? proof.value[goal.value].sid : null)

const recordRecent = (name) => {
  if (!name) return
  recent_methods.value = [name, ...recent_methods.value.filter(n => n !== name)].slice(0, MAX_RECENT)
  try { localStorage.setItem(RECENT_KEY, JSON.stringify(recent_methods.value)) } catch (e) {}
}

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
const priorityFor = (mn) => {
  const p = method_meta.value[mn]?.priority
  return typeof p === 'number' ? p : 100
}
const isAutoMethod = (mn) => Boolean(method_meta.value[mn]?.is_auto)
const isFactRewrite = (r) => r.method_name === 'rewrite' && r.target === 'fact'
const isGoalRewrite = (r) => r.method_name === 'rewrite' && r.target !== 'fact'

const compareMethods = (a, b) => (priorityFor(a) - priorityFor(b)) || a.localeCompare(b)

const allMethodNames = computed(() =>
  Object.keys(method_meta.value).length ? Object.keys(method_meta.value) : Object.keys(method_sig.value)
)

const palette_groups = computed(() => {
  const names = allMethodNames.value
  const bwd = []
  const fwd = []
  const dir = []
  const auto = []
  for (const n of names) {
    if (isAutoMethod(n)) {
      auto.push(n)
      continue
    }
    const d = directionsFor(n)
    if (d.includes('backward')) bwd.push(n)
    if (d.includes('forward')) fwd.push(n)
    if (d.includes('direct')) dir.push(n)
  }
  bwd.sort(compareMethods)
  fwd.sort(compareMethods)
  dir.sort(compareMethods)
  auto.sort(compareMethods)
  return [
    { key: 'backward', label: '← Backward', names: bwd },
    { key: 'forward', label: '→ Forward', names: fwd },
    { key: 'direct', label: '◇ Direct', names: dir },
    { key: 'auto', label: '⚡ Auto', names: auto },
  ].filter(g => g.names.length > 0)
})

const isGroupContextActive = (groupKey) => {
  if (groupKey === 'backward' || groupKey === 'auto') return goal.value !== -1
  if (groupKey === 'forward') return goal.value === -1 && facts.value.length > 0
  return goal.value !== -1 || open_goals.value.length > 0
}

const isMethodEnabled = (name, groupKey) => {
  if (!name) return false
  return isGroupContextActive(groupKey)
}

const preferredDirFor = (name) => {
  if (isAutoMethod(name)) return 'auto'
  const d = directionsFor(name)
  if (goal.value === -1 && facts.value.length > 0 && d.includes('forward')) return 'forward'
  if (goal.value !== -1 && d.includes('backward')) return 'backward'
  if (d.includes('direct')) return 'direct'
  return d[0] || 'backward'
}

const isAnyDirEnabled = (name) => {
  if (isAutoMethod(name)) return isGroupContextActive('auto')
  return directionsFor(name).some(d => isGroupContextActive(d))
}

const recent_visible = computed(() => {
  const avail = new Set(allMethodNames.value)
  return recent_methods.value.filter(n => avail.has(n))
})

const specsForMode = (mn, groupKey) => paramsFor(mn).filter(spec => {
  if (groupKey === 'forward' && spec.mode === 'goal') return false
  if ((groupKey === 'backward' || groupKey === 'auto') && spec.mode === 'fact') return false
  return true
})

const primarySpecsFor = (mn, groupKey) =>
  specsForMode(mn, groupKey).filter(spec => !spec.optional || spec.kind === 'bool')

const advSpecsFor = (mn, groupKey) =>
  specsForMode(mn, groupKey).filter(spec => spec.optional && spec.kind !== 'bool')

const hasPrimaryParams = (mn, groupKey) => primarySpecsFor(mn, groupKey).length > 0

const active_primary_specs = computed(() => active_method.value ? primarySpecsFor(active_method.value, active_dir.value) : [])
const active_adv_specs = computed(() => active_method.value ? advSpecsFor(active_method.value, active_dir.value) : [])

const specPlaceholder = (spec) => {
  if (spec.kind === 'list') return spec.placeholder ? spec.placeholder + ' (comma-separated)' : spec.name + ' (comma-separated)'
  if (spec.optional_with_facts && facts.value.length > 0) return spec.placeholder || (spec.name + ' (optional with facts)')
  return spec.placeholder || spec.name
}

const chipTitle = (name) => {
  const desc = method_meta.value[name]?.description || ''
  const specs = paramsFor(name)
  const p = specs.length ? 'params: ' + specs.map(s => s.name + (s.optional ? '?' : '')).join(', ') : '1-click'
  return desc ? `${desc} (${p})` : `${name} (${p})`
}

const canSubmitInline = computed(() => {
  if (!active_method.value || !isMethodEnabled(active_method.value, active_dir.value)) return false
  const hasLoc = active_method.value === 'rewrite' && Boolean(String(inline_params.value.loc || '').trim())
  for (const spec of active_primary_specs.value) {
    if (spec.optional) continue
    if (spec.optional_with_facts && facts.value.length > 0 && !hasLoc) continue
    const val = inline_params.value[spec.name]
    if (val === undefined || String(val).trim() === '') return false
  }
  return true
})

const inlineSubmitLabel = computed(() => {
  const hasLoc = active_method.value === 'rewrite' && Boolean(String(inline_params.value.loc || '').trim())
  const hasOptWithFacts = !hasLoc && active_primary_specs.value.some(s => s.optional_with_facts && facts.value.length > 0 && !String(inline_params.value[s.name] || '').trim())
  return hasOptWithFacts ? 'Apply w/ fact ↵' : 'Apply ↵'
})

const clearTheoremDropdown = () => {
  theorem_results.value = []
  active_thm_field.value = ''
  active_thm_idx.value = -1
}

const closeInlineBar = () => {
  active_method.value = ''
  active_dir.value = ''
  inline_params.value = {}
  show_adv_params.value = false
  loc_picker_open.value = false
  loc_ast_error.value = ''
  clearTheoremDropdown()
}

const loc_target = computed(() => {
  const lines = proof.value
  if (!lines) return null
  if (active_dir.value === 'forward' && facts.value.length > 0) {
    const fi = lines[facts.value[0]]
    if (!fi || fi.is_goal) return null
    return {
      sid: fi.sid,
      label: 'Fact',
      prefer_goal: false,
      cond_sids: facts.value.slice(1).map(i => lines[i]?.sid).filter(s => s !== undefined),
    }
  }
  if (goal.value !== -1 && lines[goal.value]) {
    return {
      sid: lines[goal.value].sid,
      label: 'Goal',
      prefer_goal: true,
      cond_sids: facts.value.map(i => lines[i]?.sid).filter(s => s !== undefined),
    }
  }
  return null
})

const loc_request_payload = computed(() => {
  const tgt = loc_target.value
  if (!tgt) return null
  return withTrust({
    theory_name: props.theory_name,
    thm_name: props.thm_name,
    vars: props.vars,
    prop: props.prop,
    steps: payloadSteps(),
    index: index.value,
    target_sid: tgt.sid,
    prefer_goal: tgt.prefer_goal,
    facts: tgt.cond_sids,
  })
})

const toggleLocPicker = async () => {
  if (loc_picker_open.value) {
    loc_picker_open.value = false
    return
  }
  const tgt = loc_target.value
  if (!tgt) return
  if (inline_params.value.loc === undefined) inline_params.value.loc = ''
  loc_picker_open.value = true
  show_adv_params.value = true
  loc_ast_error.value = ''
  // Reuse AST cache if same step index and target line.
  if (loc_ast_data.value && loc_ast_data.value.index === index.value
      && loc_ast_data.value.sid === tgt.sid
      && loc_ast_data.value.prefer_goal === tgt.prefer_goal) {
    return
  }
  const seq = ++locAstSeq
  loc_ast_loading.value = true
  try {
    const res = await api.post('/v2/subterm-ast', loc_request_payload.value)
    if (seq !== locAstSeq) return
    if (res.data.error) {
      loc_ast_data.value = null
      loc_ast_error.value = String(res.data.error)
    } else {
      loc_ast_data.value = {
        index: index.value,
        sid: tgt.sid,
        prefer_goal: tgt.prefer_goal,
        ast: res.data.ast,
        node_count: res.data.node_count,
        truncated: res.data.truncated,
      }
    }
  } catch (e) {
    if (seq === locAstSeq) {
      loc_ast_data.value = null
      loc_ast_error.value = 'Failed to load subterm AST'
    }
  } finally {
    if (seq === locAstSeq) loc_ast_loading.value = false
  }
}

const applyPickedRule = async ({ theorem, sym, loc }) => {
  inline_params.value.theorem = theorem
  inline_params.value.sym = sym
  inline_params.value.loc = loc
  loc_picker_open.value = false
  await submitInlineMethod()
}

const onInlineEsc = () => {
  if (theorem_results.value.length > 0) {
    clearTheoremDropdown()
    return
  }
  if (loc_picker_open.value) {
    loc_picker_open.value = false
    return
  }
  closeInlineBar()
}

const scrollActiveThmIntoView = async () => {
  await nextTick()
  const el = inlineBarRef.value?.querySelector(`[data-thm-idx="${active_thm_idx.value}"]`)
  if (el && el.scrollIntoView) el.scrollIntoView({ block: 'nearest' })
}

const onInlineInputKey = (e, spec) => {
  const isThmOpen = spec.kind === 'theorem' && active_thm_field.value === spec.name && theorem_results.value.length > 0
  if (isThmOpen && e.key === 'ArrowDown') {
    e.preventDefault()
    active_thm_idx.value = (active_thm_idx.value + 1) % theorem_results.value.length
    scrollActiveThmIntoView()
    return
  }
  if (isThmOpen && e.key === 'ArrowUp') {
    e.preventDefault()
    active_thm_idx.value = active_thm_idx.value <= 0 ? theorem_results.value.length - 1 : active_thm_idx.value - 1
    scrollActiveThmIntoView()
    return
  }
  if (e.key === 'Enter') {
    e.preventDefault()
    if (isThmOpen && active_thm_idx.value >= 0 && theorem_results.value[active_thm_idx.value]) {
      pickTheorem(spec.name, theorem_results.value[active_thm_idx.value].name)
    } else {
      submitInlineMethod()
    }
  }
}

const clickMethodChip = async (name, groupKey) => {
  if (!isMethodEnabled(name, groupKey)) return
  const primary = primarySpecsFor(name, groupKey)
  if (primary.length === 0) {
    closeInlineBar()
    const args = {}
    const dirs = directionsFor(name)
    if (dirs.includes('backward') && dirs.includes('forward') && groupKey === 'forward') args.target = 'fact'
    await apply_method(name, args)
    return
  }
  if (active_method.value === name && active_dir.value === groupKey) {
    closeInlineBar()
    return
  }
  active_method.value = name
  active_dir.value = groupKey
  show_adv_params.value = false
  clearTheoremDropdown()
  const next = {}
  for (const spec of specsForMode(name, groupKey)) {
    if (spec.default !== undefined) next[spec.name] = spec.default
  }
  inline_params.value = next
  await nextTick()
  const firstInputSpec = primary.find(s => s.kind !== 'bool')
  if (firstInputSpec) {
    const el = inlineInputEls.get(firstInputSpec.name)
    if (el && el.focus) el.focus()
  }
  if (inlineBarRef.value?.scrollIntoView) {
    inlineBarRef.value.scrollIntoView({ block: 'nearest' })
  }
}

const pickTheorem = (specName, thmName) => {
  inline_params.value[specName] = thmName
  clearTheoremDropdown()
  if (canSubmitInline.value) submitInlineMethod()
}

const submitInlineMethod = async () => {
  if (!active_method.value || !canSubmitInline.value) return
  const mn = active_method.value
  const dir = active_dir.value
  const args = {}
  for (const [k, v] of Object.entries(inline_params.value)) {
    if (v !== undefined && String(v).trim() !== '') {
      const val = typeof v === 'string' ? v.trim() : v
      const spec = specsForMode(mn, dir).find(s => s.name === k)
      if (spec?.kind === 'bool' && spec.default !== undefined && String(val) === String(spec.default)) continue
      args[k] = val
    }
  }
  const dirs = directionsFor(mn)
  if (dirs.includes('backward') && dirs.includes('forward') && dir === 'forward') {
    args.target = 'fact'
  }
  await apply_method(mn, args)
  closeInlineBar()
}

// Automatically dismiss the inline parameter bar if selection changes invalidate it,
// and clear any open loc picker when target changes.
watch([goal, () => facts.value.length, () => open_goals.value.length, index], () => {
  loc_picker_open.value = false
  loc_ast_data.value = null
  loc_ast_error.value = ''
  if (active_method.value && !isMethodEnabled(active_method.value, active_dir.value)) {
    closeInlineBar()
  }
})

const derive_suggestions = computed(() => goal.value !== -1 ? [] : search_res.value.filter(r => !r.fuzzy && !isFactRewrite(r)))
const rewrite_suggestions = computed(() => goal.value !== -1
  ? search_res.value.filter(r => !r.fuzzy && isGoalRewrite(r))
  : search_res.value.filter(r => !r.fuzzy && isFactRewrite(r)))
const backward_suggestions = computed(() => goal.value === -1 ? [] : search_res.value.filter(r => !r.fuzzy && !isGoalRewrite(r)))
const suggestCount = computed(() => derive_suggestions.value.length + rewrite_suggestions.value.length + backward_suggestions.value.length)

const isDockCompact = computed(() => {
  if (goal.value !== -1 || facts.value.length > 0 || active_method.value) return false
  if (active_tab.value === 'suggest') return !suggestCount.value && !searching.value
  return open_goals.value.length === 0
})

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
      recordRecent(input.step.method_name)
      if (result.data.new_items) {
        input.step.new_ids = result.data.new_items.map(ni => ni.sid)
        input.step.new_items = result.data.new_items
      }
      if (input.step.goal == null && typeof result.data.history_entry?.goal === 'number') {
        input.step.goal = result.data.history_entry.goal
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

const search_theorems = async (pattern, fieldName = '') => {
  const seq = ++thmSeq
  if (fieldName) active_thm_field.value = fieldName
  active_thm_idx.value = -1
  if (!pattern || pattern.length < 2) {
    theorem_results.value = []
    return
  }
  try {
    const res = await api.post('/theorem-search', { theory_name: props.theory_name, thm_name: props.thm_name, pattern })
    if (seq !== thmSeq) return
    theorem_results.value = res.data.results || []
    active_thm_idx.value = -1
  } catch (e) {
    if (seq !== thmSeq) return
    theorem_results.value = []
  }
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

const isEditableTarget = (el) => {
  if (!el || !el.tagName) return false
  const tag = el.tagName.toLowerCase()
  return tag === 'input' || tag === 'textarea' || tag === 'select' || Boolean(el.isContentEditable)
}

const onGlobalKeydown = (e) => {
  if (document.querySelector('.ph-modal-overlay')) return
  const mod = e.ctrlKey || e.metaKey
  if (mod && e.key.toLowerCase() === 's') {
    e.preventDefault()
    emit_save()
    return
  }
  const typing = isEditableTarget(e.target)
  if (!typing && mod && !e.shiftKey && e.key.toLowerCase() === 'z') {
    e.preventDefault()
    step_backward()
    return
  }
  if (!typing && mod && (e.key.toLowerCase() === 'y' || (e.shiftKey && e.key.toLowerCase() === 'z'))) {
    e.preventDefault()
    step_forward()
    return
  }
  if (!typing && e.altKey && e.key === 'ArrowLeft') {
    e.preventDefault()
    step_backward()
    return
  }
  if (!typing && e.altKey && e.key === 'ArrowRight') {
    e.preventDefault()
    step_forward()
    return
  }
  if (e.key === 'Escape') {
    if (show_trust.value) {
      show_trust.value = false
    } else if (theorem_results.value.length > 0) {
      clearTheoremDropdown()
    } else if (loc_picker_open.value) {
      loc_picker_open.value = false
    } else if (active_method.value) {
      closeInlineBar()
    } else if (!typing && (goal.value !== -1 || facts.value.length > 0)) {
      goal.value = -1
      facts.value = []
      match_thm()
    }
  }
}

onMounted(() => {
  document.addEventListener('click', onDocClick)
  window.addEventListener('keydown', onGlobalKeydown)
  if (props.prop) init_proof()
})
onBeforeUnmount(() => {
  document.removeEventListener('click', onDocClick)
  window.removeEventListener('keydown', onGlobalKeydown)
})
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
.tab-content { flex-shrink: 0; max-height: 44%; overflow-y: auto; padding: 8px 12px; background: var(--ph-surface-2); }
.tab-content.tab-compact { padding: 6px 12px; }
.tab-content.tab-picker-open { max-height: 62%; }

/* Flat full chip palette */
.palette-tab { display: flex; flex-direction: column; gap: 6px; }
.palette-row { display: flex; align-items: flex-start; gap: 8px; }
.palette-recent { padding-bottom: 6px; border-bottom: 1px solid var(--ph-border); }
.palette-lbl { font-size: 11px; font-weight: 600; color: var(--ph-ink-2); width: 78px; flex-shrink: 0; padding-top: 3px; white-space: nowrap; }
.palette-lbl-dim { color: var(--ph-ink-subtle); }
.palette-chips { display: flex; flex-wrap: wrap; gap: 4px 5px; flex: 1; min-width: 0; }
.method-chip {
  font-family: var(--ph-font-mono); font-size: 12px; line-height: 1.3;
  padding: 2px 7px; border-radius: 4px;
  border: 1px solid var(--ph-border-strong); background: var(--ph-surface); color: var(--ph-ink);
  cursor: pointer; white-space: nowrap;
}
.method-chip:hover:not(:disabled) { border-color: var(--ph-accent); color: var(--ph-accent); background: var(--ph-accent-soft); }
.method-chip:disabled { opacity: 0.36; cursor: not-allowed; background: var(--ph-surface-2); }
.method-chip.chip-auto { color: var(--ph-ok); border-color: #bbf7d0; background: var(--ph-ok-bg); }
.method-chip.chip-auto:hover:not(:disabled) { border-color: var(--ph-ok); background: #dcfce7; }
.method-chip.chip-auto:disabled { color: var(--ph-ink-muted); border-color: var(--ph-border); background: var(--ph-surface-2); }
.method-chip.chip-active { background: var(--ph-accent); border-color: var(--ph-accent); color: #fff; font-weight: 600; }
.chip-dots { opacity: 0.55; margin-left: 1px; }

/* Inline parameter bar */
.inline-bar {
  margin-top: 4px; padding: 7px 9px;
  border: 1px solid var(--ph-accent); border-radius: 6px;
  background: var(--ph-surface);
  display: flex; flex-direction: column; gap: 6px;
}
.inline-bar-row { display: flex; align-items: center; flex-wrap: wrap; gap: 6px; }
.inline-method { font-family: var(--ph-font-mono); font-size: 12px; font-weight: 700; color: var(--ph-accent); flex-shrink: 0; }
.inline-bool { display: inline-flex; align-items: center; gap: 4px; font-family: var(--ph-font-mono); font-size: 12px; color: var(--ph-ink-2); cursor: pointer; flex-shrink: 0; }
.inline-adv-row { display: flex; flex-direction: column; gap: 5px; padding-top: 5px; border-top: 1px solid var(--ph-border); }

.param-row { display: flex; align-items: center; gap: 6px; }
.param-label { font-size: 12px; color: var(--ph-ink-2); min-width: 68px; flex-shrink: 0; }
.param-opt { color: var(--ph-ink-subtle); }
.param-input-wrap { position: relative; flex: 1; min-width: 150px; }
.param-input { padding: 3px 7px; font-size: 12.5px; }
.theorem-dropdown { position: absolute; bottom: calc(100% + 2px); left: 0; right: 0; z-index: 100; background: var(--ph-surface); border: 1px solid var(--ph-border-strong); border-radius: 5px; max-height: 180px; overflow-y: auto; box-shadow: 0 -4px 12px rgba(0,0,0,0.08); }
.theorem-item { padding: 4px 8px; cursor: pointer; font-size: 11.5px; display: flex; gap: 8px; }
.theorem-item:hover, .theorem-item-active { background: var(--ph-accent-soft); }
.th-name { font-family: var(--ph-font-mono); color: var(--ph-accent); flex-shrink: 0; }
.th-prop { font-family: var(--ph-font-mono); color: var(--ph-ink-muted); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }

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
.fuzzy-item { margin: 4px 0 6px 6px; border-left: 2px solid var(--ph-border-strong); padding-left: 6px; }
.fuzzy-head, .fuzzy-match { display: flex; align-items: baseline; gap: 6px; font-size: 12px; }
.fuzzy-match { padding: 2px 6px; cursor: pointer; border-radius: 3px; font-size: 11.5px; }
.fuzzy-match:hover { background: var(--ph-warn-bg); }
.fuzzy-facts { font-family: var(--ph-font-mono); color: var(--ph-warn); }

.proof-footer {
  display: flex; align-items: center; justify-content: space-between;
  padding: 6px 12px; border-top: 1px solid var(--ph-border); background: var(--ph-surface); flex-shrink: 0;
}
.proof-footer-left { display: flex; align-items: center; gap: 12px; min-width: 0; }
.proof-status { font-family: var(--ph-font-mono); font-size: 11px; color: var(--ph-ink-muted); }
.proof-shortcuts { font-family: var(--ph-font-mono); font-size: 10.5px; color: var(--ph-ink-subtle); }
@media (max-width: 680px) { .proof-shortcuts { display: none; } }
</style>
