<template>
  <div class="editor-container">
    <AppNavbar>
      <template #left>
        <FileSidebar
          title="Theory Files"
          :files="filelist"
          :active="filename"
          :show-create="true"
          @open="open_file"
          @create="create_file"
          @rename="rename_file"
          @delete="delete_file"
        />
      </template>
      <template #right>
        <span v-if="filename" class="nav-meta">{{ filename }}.pyhol</span>
        <span v-if="saving" class="nav-meta">Saving...</span>
        <span v-if="validating" class="nav-meta">Validating...</span>
      </template>
    </AppNavbar>

    <div class="main-content" :class="{ 'proving-mode': proving >= 0 }">
      <div ref="theoryPanelRef" class="theory-panel">
        <div v-if="loading" class="state-view"><div class="ph-spinner"></div><p>Loading...</p></div>
        <div v-else-if="!filename" class="state-view"><p>Select a theory file from the sidebar.</p></div>

        <div v-else-if="theory" class="theory-body">
          <!-- Toolbar & Metadata -->
          <div class="file-header">
            <div class="file-toolbar">
              <button class="ph-btn ph-btn-sm ph-btn-primary" @click="validate_all(false)" :disabled="validating">Validate All</button>
              <button class="ph-btn ph-btn-sm" @click="validate_all(true)" :disabled="validating" title="Ignore cache and re-validate">Force</button>
              <button class="ph-btn ph-btn-sm" @click="metaOpen = !metaOpen">Metadata {{ metaOpen ? '▾' : '▸' }}</button>

              <span v-if="statusCounts.total > 0" class="status-line">
                <span v-if="statusCounts.valid" class="st-ok">{{ statusCounts.valid }} valid</span>
                <span v-if="statusCounts.axiom" class="st-info">{{ statusCounts.axiom }} axiom</span>
                <span v-if="statusCounts.unproved" class="st-muted">{{ statusCounts.unproved }} unproved</span>
                <span v-if="statusCounts.failed" class="st-err">{{ statusCounts.failed }} failed</span>
              </span>

              <div ref="addMenuRef" class="add-dropdown ms-auto">
                <button type="button" class="ph-btn ph-btn-sm ph-btn-success" @click.stop="addMenuOpen = !addMenuOpen">+ Add Item ▾</button>
                <div v-if="addMenuOpen" class="add-menu">
                  <template v-for="spec in schemaItems" :key="spec.ty">
                    <div v-if="spec.divider_before" class="add-menu-div"></div>
                    <button type="button" class="add-menu-item" @click="handleAddItem(spec.ty)">
                      <span class="add-kw">{{ spec.keyword }}</span>
                      <span>{{ spec.label }}</span>
                    </button>
                  </template>
                </div>
              </div>
            </div>

            <div v-if="metaOpen" class="meta-box">
              <div class="meta-grid">
                <div class="meta-cell">
                  <span class="meta-key">theory</span>
                  <span class="meta-val">{{ theory.name }}</span>
                </div>
                <div class="meta-cell">
                  <label class="meta-key">imports</label>
                  <input class="ph-input meta-input" v-model="meta_imports" placeholder="space or comma separated" />
                </div>
                <div class="meta-cell">
                  <label class="meta-key">domains</label>
                  <input class="ph-input meta-input" v-model="meta_domains" placeholder="comma-separated" />
                </div>
                <div class="meta-cell meta-wide">
                  <label class="meta-key">description</label>
                  <input class="ph-input ph-input-sans meta-input" v-model="meta_description" />
                </div>
              </div>
              <div class="meta-actions">
                <button class="ph-btn ph-btn-xs" @click="save_metadata" :disabled="saving">Save Metadata</button>
              </div>
            </div>
          </div>

          <!-- Items list (long-press draggable, hover-only actions) -->
          <div ref="itemsListRef" class="items-sheet">
            <div
              v-for="(item, index) in theory.content"
              :key="item._uid || index"
              :data-drag-index="index"
              class="item-wrapper ph-drop-indicator"
              :class="{
                'ph-drag-holding': holdingIndex === index,
                'ph-drag-source': draggingIndex === index,
                'ph-drop-before': dropSlot === index && draggingIndex !== index && draggingIndex !== index - 1,
                'ph-drop-after': index === theory.content.length - 1 && dropSlot === theory.content.length && draggingIndex !== theory.content.length - 1
              }"
            >
              <!-- Header item -->
              <div
                v-if="item.ty === 'header'"
                class="item-row item-header-row ph-hover-host"
                :class="{ 'item-selected': selected === index }"
                @pointerdown="onItemPointerDown(index, $event)"
                @click="onItemClick(index)"
              >
                <span class="ph-drag-grip" data-drag-handle title="Drag or hold to reorder" aria-hidden="true">⋮⋮</span>
                <span class="hdr-mark">§</span>
                <span class="item-header-text" :class="'hdr-d-' + Math.min(5, item.depth || 0)">
                  {{ item.name || '(header)' }}
                </span>
                <div class="item-actions ph-hover-actions" @click.stop>
                  <button class="ph-btn ph-btn-xs" @click="toggle_edit(index)">{{ editing === index ? 'Close' : 'Edit' }}</button>
                  <button class="ph-btn ph-btn-xs ph-btn-danger-ghost" @click="remove_item(index)" title="Delete">✕</button>
                </div>
              </div>

              <!-- Regular item -->
              <div
                v-else
                class="item-block ph-hover-host"
                :class="{
                  'item-selected': selected === index,
                  'item-error': item._error || item.fun_error || thm_status[item.name] === 'STEP_FAILED'
                }"
                @pointerdown="onItemPointerDown(index, $event)"
                @click="onItemClick(index)"
              >
                <div class="item-row">
                  <span class="ph-drag-grip" data-drag-handle title="Drag or hold to reorder" aria-hidden="true">⋮⋮</span>
                  <span class="item-idx">{{ index }}</span>
                  <span class="item-type">{{ typeLabel(item.ty) }}</span>
                  <span class="item-name">{{ item.name || '' }}</span>
                  <span v-if="item.ty === 'def.ax' && item.overloaded" class="item-tag">overloaded</span>
                  <span v-if="item.fun_error" class="item-tag item-tag-warn" :title="item.fun_error">axiom fallback</span>

                  <span
                    v-if="thm_status[item.name]"
                    class="item-status"
                    :class="'status-' + thm_status[item.name].toLowerCase()"
                    :title="thm_errors[item.name] || ''"
                  >{{ statusIcon(thm_status[item.name]) }} {{ statusWord(thm_status[item.name]) }}</span>

                  <div class="item-actions ph-hover-actions" @click.stop>
                    <button class="ph-btn ph-btn-xs" @click="toggle_edit(index)" title="Edit">{{ editing === index ? 'Close' : 'Edit' }}</button>
                    <button v-if="item.ty === 'thm'" class="ph-btn ph-btn-xs ph-btn-primary" @click="toggle_prove(index)" title="Prove">
                      {{ proving === index ? 'Close' : 'Prove' }}
                    </button>
                    <button class="ph-btn ph-btn-xs ph-btn-danger-ghost" @click="remove_item(index)" title="Delete">✕</button>
                  </div>
                </div>

                <div v-if="item.display" class="item-content">
                  <template v-if="item.ty === 'thm' || item.ty === 'thm.ax'">
                    <div v-if="formatVarsDisplay(item.display.vars)" class="item-fixes">fixes {{ formatVarsDisplay(item.display.vars) }}</div>
                    <div class="item-prop-text">{{ formatDisplay(item.display.prop) }}</div>
                    <div v-if="item.attributes && item.attributes.length" class="item-attrs">[{{ item.attributes.join(', ') }}]</div>
                  </template>
                  <template v-else-if="item.ty === 'def.ax'">
                    <div class="item-type-sig">:: {{ formatDisplay(item.display.type) }}</div>
                  </template>
                  <template v-else-if="item.ty === 'def'">
                    <div class="item-type-sig">:: {{ formatDisplay(item.display.type) }}</div>
                    <div class="item-prop-text">= {{ formatDisplay(item.display.prop) }}</div>
                    <div v-if="item.attributes && item.attributes.length" class="item-attrs">[{{ item.attributes.join(', ') }}]</div>
                  </template>
                  <template v-else-if="item.ty === 'def.ind'">
                    <template v-if="item.display.groups && item.display.groups.length">
                      <div v-for="(grp, gi) in item.display.groups" :key="gi" class="item-subblock">
                        <div class="item-type-sig"><b>{{ gi === 0 ? 'fun' : 'and' }}</b> {{ grp.name }} :: {{ formatDisplay(grp.type) }}</div>
                        <div v-if="grp.measure" class="item-clause">measure {{ formatDisplay(grp.measure) }}</div>
                        <div v-if="grp.relation" class="item-clause">relation {{ formatDisplay(grp.relation) }}</div>
                        <div v-if="grp.wf" class="item-clause">wf {{ formatDisplay(grp.wf) }}</div>
                        <div v-if="grp.descent" class="item-clause">descent {{ formatDisplay(grp.descent) }}</div>
                        <div v-if="grp.size_change" class="item-clause">size_change</div>
                        <div v-for="(r, ri) in asLines(grp.rules)" :key="ri" class="item-rule">| {{ r }}</div>
                      </div>
                    </template>
                    <template v-else>
                      <div class="item-type-sig">:: {{ formatDisplay(item.display.type) }}</div>
                      <div v-if="hasClauseVal(item.display.measure)" class="item-clause">measure {{ formatLines(item.display.measure) }}</div>
                      <div v-if="hasClauseVal(item.display.relation)" class="item-clause">relation {{ formatLines(item.display.relation) }}</div>
                      <div v-if="hasClauseVal(item.display.wf)" class="item-clause">wf {{ formatLines(item.display.wf) }}</div>
                      <div v-if="hasClauseVal(item.display.descent)" class="item-clause">descent {{ formatLines(item.display.descent) }}</div>
                      <div v-if="item.display.size_change" class="item-clause">size_change</div>
                      <div v-for="(r, ri) in asLines(item.display.rules)" :key="ri" class="item-rule">| {{ r }}</div>
                    </template>
                  </template>
                  <template v-else-if="item.ty === 'def.pred'">
                    <div class="item-type-sig">:: {{ formatDisplay(item.display.type) }}</div>
                    <div v-for="(r, ri) in asLines(item.display.rules)" :key="ri" class="item-rule">| {{ r }}</div>
                  </template>
                  <template v-else-if="item.ty === 'type.ind'">
                    <template v-if="item.display.groups && item.display.groups.length">
                      <div v-for="(grp, gi) in item.display.groups" :key="gi" class="item-subblock">
                        <div class="item-type-sig"><b>{{ gi === 0 ? 'datatype' : 'and' }}</b> {{ formatDisplay(grp.type) }}</div>
                        <div v-for="(c, ci) in asLines(grp.constrs)" :key="ci" class="item-rule">| {{ c }}</div>
                      </div>
                    </template>
                    <template v-else>
                      <div class="item-type-sig">{{ formatDisplay(item.display.type) }}</div>
                      <div v-for="(c, ci) in asLines(item.display.constrs)" :key="ci" class="item-rule">| {{ c }}</div>
                    </template>
                  </template>
                  <template v-else-if="item.ty === 'type.ax'">
                    <div class="item-type-sig">{{ formatDisplay(item.display.type) }}</div>
                  </template>
                  <template v-else-if="item.ty === 'type.abbrev'">
                    <div class="item-type-sig">
                      <span v-if="item.args && item.args.length">{{ item.args.map(a => "'" + a).join(' ') }} </span>
                      = {{ formatDisplay(item.display.def) }}
                    </div>
                  </template>
                  <template v-else-if="item.ty === 'type.quot'">
                    <div class="item-prop-text">({{ item.abs }}, {{ item.rep }}) {{ formatDisplay(item.display.rel) }}</div>
                    <div v-if="item.display.domain" class="item-clause">domain {{ formatDisplay(item.display.domain) }}</div>
                  </template>
                  <template v-else-if="item.ty === 'class'">
                    <div class="item-prop-text">= {{ item.display.body || '(marker class)' }}</div>
                  </template>
                  <div v-if="thm_errors[item.name]" class="item-inline-err">{{ thm_errors[item.name] }}</div>
                </div>
              </div>

              <!-- Clean Inline Edit Panel -->
              <div v-if="editing === index" class="edit-section" @click.stop>
                <div class="edit-head">
                  <span class="edit-title">
                    <span class="item-type">{{ typeLabel(item.ty) }}</span>
                    <span>{{ item.name || 'New item' }}</span>
                  </span>
                  <div class="edit-head-right">
                    <span class="edit-tip">Tab converts \forall, \lambda, --&gt;</span>
                    <button type="button" class="ph-btn ph-btn-xs ph-btn-ghost" @click="close_edit" title="Close">✕</button>
                  </div>
                </div>

                <div class="edit-body">
                  <HeaderEdit v-if="item.ty === 'header'" :item="item" :ref="setEditRef" />
                  <ConstantEdit v-else-if="item.ty === 'def.ax'" :item="item" :ext="item.ext" :ref="setEditRef" />
                  <DefinitionEdit v-else-if="item.ty === 'def'" :item="item" :ext="item.ext" :attribute-options="attributesFor('def')" :ref="setEditRef" />
                  <DatatypeEdit v-else-if="item.ty === 'type.ind'" :item="item" :ext="item.ext" :ref="setEditRef" />
                  <TypeAbbrevEdit v-else-if="item.ty === 'type.abbrev'" :item="item" :ref="setEditRef" />
                  <QuotientEdit v-else-if="item.ty === 'type.quot'" :item="item" :ext="item.ext" :ref="setEditRef" />
                  <ClassEdit v-else-if="item.ty === 'class'" :item="item" :ext="item.ext" :ref="setEditRef" />
                  <FunEdit v-else-if="item.ty === 'def.ind'" :item="item" :ext="item.ext" :fun-clauses="item_schema.fun_clauses" :ref="setEditRef" />
                  <InductiveEdit v-else-if="item.ty === 'def.pred'" :item="item" :ext="item.ext" :ref="setEditRef" />
                  <TheoremEdit v-else-if="item.ty === 'thm' || item.ty === 'thm.ax'" :item="item" :ext="item.ext" :attribute-options="attributesFor(item.ty)" :ref="setEditRef" />
                  <AxTypeEdit v-else-if="item.ty === 'type.ax'" :item="item" :ext="item.ext" :ref="setEditRef" />

                  <div v-if="editFeedback" class="edit-feedback" :class="editFeedback.ok ? 'ok' : 'err'">
                    {{ editFeedback.ok ? '✓' : '✗' }} {{ editFeedback.text }}
                  </div>
                </div>

                <div class="edit-foot">
                  <button type="button" class="ph-btn ph-btn-sm" @click="check_item(index)" :disabled="saving">Check</button>
                  <div class="edit-foot-right">
                    <button type="button" class="ph-btn ph-btn-sm ph-btn-ghost" @click="close_edit">Cancel</button>
                    <button type="button" class="ph-btn ph-btn-sm ph-btn-success" @click="save_item(index)" :disabled="saving">Save</button>
                  </div>
                </div>
              </div>
            </div>
          </div>
        </div>
      </div>

      <!-- Proof panel -->
      <div v-if="proving >= 0 && proving_item" class="proof-panel">
        <ProofArea
          :key="'proof-' + theory.name + '-' + proving_item.name + '-' + proving"
          :theory_name="theory.name"
          :thm_name="proving_item.name"
          :vars="proving_item.vars"
          :prop="proving_item.prop"
          :old_steps="proving_item.steps"
          :ref="el => { if (el) proof_area_ref = el }"
          @save-steps="(steps) => save_proof(proving, steps)"
          @set-message="msg => toast(msg)"
          @set-context="handle_set_context"
          @query="handle_query"
          @close-prove="toggle_prove(proving)"
        />
      </div>

      <!-- History panel -->
      <div v-if="proving >= 0" class="history-panel">
        <ProofHistory :history="proof_history" :history-idx="proof_history_idx" :open-goals="open_goals" @goto-step="proof_goto_step" />
      </div>
    </div>

    <!-- Query modal -->
    <div v-if="query" class="ph-modal-overlay" @click.self="handle_query_cancel">
      <div class="ph-modal-card">
        <div class="ph-modal-header">
          <h5 class="ph-modal-title">{{ query.title }}</h5>
          <button type="button" class="ph-btn ph-btn-xs ph-btn-ghost" @click="handle_query_cancel">✕</button>
        </div>
        <div class="ph-modal-body">
          <ProofQuery :query="query" @query-ok="handle_query_ok" @query-cancel="handle_query_cancel" />
        </div>
      </div>
    </div>

    <!-- Toast -->
    <Transition name="toast">
      <div v-if="message" class="ph-toast" :class="message.type === 'error' ? 'ph-toast-error' : 'ph-toast-ok'">
        <span>{{ message.type === 'error' ? '✗' : '✓' }}</span>
        <span class="ph-toast-text">{{ message.data }}</span>
        <button class="ph-toast-close" @click="message = null">&times;</button>
      </div>
    </Transition>
  </div>
</template>

<script setup>
import { ref, computed, onMounted, onBeforeUnmount } from 'vue'
import api from '../api'
import { withTrust } from '../api/trust'
import { useLongPressDrag } from '../composables/useLongPressDrag'
import AppNavbar from '../components/AppNavbar.vue'
import FileSidebar from '../components/FileSidebar.vue'
import TheoremEdit from '../components/items/TheoremEdit.vue'
import ConstantEdit from '../components/items/ConstantEdit.vue'
import DefinitionEdit from '../components/items/DefinitionEdit.vue'
import DatatypeEdit from '../components/items/DatatypeEdit.vue'
import TypeAbbrevEdit from '../components/items/TypeAbbrevEdit.vue'
import QuotientEdit from '../components/items/QuotientEdit.vue'
import ClassEdit from '../components/items/ClassEdit.vue'
import FunEdit from '../components/items/FunEdit.vue'
import InductiveEdit from '../components/items/InductiveEdit.vue'
import HeaderEdit from '../components/items/HeaderEdit.vue'
import AxTypeEdit from '../components/items/AxTypeEdit.vue'
import ProofArea from '../components/proof/ProofArea.vue'
import ProofHistory from '../components/proof/ProofHistory.vue'
import ProofQuery from '../components/proof/ProofQuery.vue'

const filelist = ref([])
const item_schema = ref({ items: [], attributes: [], fun_clauses: [] })
const filename = ref(null)
const theory = ref(null)
const loading = ref(false)
const saving = ref(false)
const message = ref(null)
const query = ref(undefined)
const selected = ref(-1)
const editing = ref(-1)
const editFeedback = ref(null)
const proving = ref(-1)
const proving_item = ref(null)
const open_goals = ref([])
const metaOpen = ref(true)
const addMenuOpen = ref(false)
const thm_status = ref({})
const thm_errors = ref({})
const validating = ref(false)
const meta_imports = ref('')
const meta_domains = ref('')
const meta_description = ref('')
const proof_history = ref([])
const proof_history_idx = ref(-1)

const theoryPanelRef = ref(null)
const itemsListRef = ref(null)
const addMenuRef = ref(null)

let edit_ref = null
let proof_area_ref = null
let toastTimer = null
let uidCounter = 0
const nextUid = () => 'it_' + (++uidCounter)

const setEditRef = (el) => { if (el) edit_ref = el }
const schemaItems = computed(() => item_schema.value.items || [])
const attributesFor = (ty) => (item_schema.value.attributes || []).filter(a => (a.targets || []).includes(ty))

const statusCounts = computed(() => {
  const c = { valid: 0, axiom: 0, unproved: 0, failed: 0, total: 0 }
  for (const it of theory.value?.content || []) {
    if (it.ty !== 'thm' && it.ty !== 'thm.ax') continue
    const st = thm_status.value[it.name]
    if (!st) continue
    c.total++
    if (st === 'VALID') c.valid++
    else if (st === 'AXIOM') c.axiom++
    else if (st === 'STEP_FAILED' || st === 'DEP_FAILED') c.failed++
    else c.unproved++
  }
  return c
})

const remapIndex = (cur, from, dest) => {
  if (cur < 0) return cur
  if (cur === from) return dest
  if (from < dest && cur > from && cur <= dest) return cur - 1
  if (dest < from && cur >= dest && cur < from) return cur + 1
  return cur
}

const reorder_item = async (fromIndex, destIndex) => {
  const content = theory.value?.content
  if (!content || fromIndex === destIndex || fromIndex < 0 || destIndex < 0 || fromIndex >= content.length || destIndex >= content.length) return
  const [moved] = content.splice(fromIndex, 1)
  content.splice(destIndex, 0, moved)

  selected.value = remapIndex(selected.value, fromIndex, destIndex)
  editing.value = remapIndex(editing.value, fromIndex, destIndex)
  proving.value = remapIndex(proving.value, fromIndex, destIndex)

  if (await persist()) {
    await reload_file()
    if (proving.value >= 0 && theory.value?.content[proving.value]) proving_item.value = theory.value.content[proving.value]
    toast({ type: 'OK', data: `Moved "${moved.name || typeLabel(moved.ty)}"` })
  }
}

const { holdingIndex, draggingIndex, dropSlot, onItemPointerDown, consumeClickSuppression } = useLongPressDrag({
  getListElement: () => itemsListRef.value,
  getScrollElement: () => theoryPanelRef.value,
  onReorder: reorder_item,
})

const onItemClick = (index) => { if (!consumeClickSuppression()) selected.value = index }

const handle_set_context = (data) => {
  proof_history.value = data.history || []
  proof_history_idx.value = data.history_idx ?? -1
  open_goals.value = data.open_goals || []
}
const handle_query = (q) => { query.value = q }
const handle_query_ok = (vals) => { query.value?.resolve?.(vals); query.value = undefined }
const handle_query_cancel = () => { query.value?.resolve?.(undefined); query.value = undefined }

const toast = (msg) => {
  message.value = msg
  clearTimeout(toastTimer)
  if (msg && msg.type !== 'error') toastTimer = setTimeout(() => { message.value = null }, 3000)
}

const applyLoadedTheory = (data) => {
  if (data.item_schema) item_schema.value = data.item_schema
  ;(data.content || []).forEach(item => { item._from_disk = true; item._uid = nextUid() })
  theory.value = data
  meta_imports.value = (data.imports || []).join('\n')
  meta_domains.value = (data.domains || []).join(', ')
  meta_description.value = data.description || ''
  if (data.cached_statuses) {
    thm_status.value = { ...data.cached_statuses }
    thm_errors.value = { ...(data.cached_errors || {}) }
  } else compute_thm_status()
}

const load_files = async () => {
  try {
    const res = await api.post('/find-files')
    filelist.value = res.data.theories
    if (res.data.item_schema) item_schema.value = res.data.item_schema
  } catch (e) { toast({ type: 'error', data: 'Failed to load file list' }) }
}

const open_file = async (name) => {
  if (loading.value) return
  loading.value = true
  filename.value = name
  theory.value = null
  close_edit()
  proving.value = -1
  selected.value = -1
  metaOpen.value = true
  try {
    const res = await api.post('/load-json-file', { filename: name, line_length: 80 })
    applyLoadedTheory(res.data)
  } catch (e) { toast({ type: 'error', data: 'Failed to load ' + name }) }
  finally { loading.value = false }
}

const reload_file = async () => {
  if (!filename.value) return
  loading.value = true
  try {
    const res = await api.post('/load-json-file', { filename: filename.value, line_length: 80 })
    applyLoadedTheory(res.data)
  } catch (e) { toast({ type: 'error', data: 'Failed to reload' }) }
  finally { loading.value = false }
}

const create_file = async () => {
  const name = prompt('New theory name:')
  if (!name) return
  saving.value = true
  try {
    await api.post('/save-file', { filename: name, content: { name, imports: [], domains: [], description: '', content: [] } })
    await load_files()
    await open_file(name)
    toast({ type: 'OK', data: `Created ${name}` })
  } catch (e) { toast({ type: 'error', data: 'Failed to create file' }) }
  finally { saving.value = false }
}

const rename_file = async (oldName) => {
  if (!oldName) return
  const newName = prompt(`Rename file "${oldName}" to:`, oldName)
  if (!newName || newName === oldName) return
  try {
    const res = await api.post('/rename-file', { old: oldName, new: newName })
    if (!res.data.ok) { toast({ type: 'error', data: res.data.error || 'Rename failed' }); return }
    await load_files()
    if (filename.value === oldName) await open_file(newName)
    toast({ type: 'OK', data: `Renamed to ${newName}` })
  } catch (e) { toast({ type: 'error', data: 'Rename failed' }) }
}

const delete_file = async (name = null) => {
  const target = name || filename.value
  if (!target || !confirm(`Delete file "${target}"? This cannot be undone.`)) return
  try {
    await api.put('/remove-file', { filename: target })
    if (target === filename.value) { filename.value = null; theory.value = null }
    await load_files()
    toast({ type: 'OK', data: 'File deleted' })
  } catch (e) { toast({ type: 'error', data: 'Failed to delete file' }) }
}

const TRANSIENT_KEYS = ['_error', '_from_disk', '_uid', 'display', 'edit', 'ext', 'error', 'fun_error', 'derived_count']
const stripTransient = (item) => {
  const copy = { ...item }
  for (const k of TRANSIENT_KEYS) delete copy[k]
  return copy
}

const persist = async () => {
  if (!theory.value) return false
  saving.value = true
  try {
    await api.post('/save-file', {
      filename: filename.value,
      content: {
        name: theory.value.name, imports: theory.value.imports || [],
        domains: theory.value.domains || [], description: theory.value.description || '',
        content: theory.value.content.map(stripTransient)
      }
    })
    return true
  } catch (e) { toast({ type: 'error', data: 'Failed to save to disk' }); return false }
  finally { saving.value = false }
}

const save_metadata = async () => {
  if (!theory.value) return
  theory.value.imports = meta_imports.value.split(/[\n,]+/).map(s => s.trim()).filter(Boolean)
  theory.value.domains = meta_domains.value.split(',').map(s => s.trim()).filter(Boolean)
  theory.value.description = meta_description.value
  if (await persist()) { await reload_file(); toast({ type: 'OK', data: 'Metadata saved' }) }
}

const handleAddItem = (ty) => {
  addMenuOpen.value = false
  if (!theory.value) return
  const spec = schemaItems.value.find(s => s.ty === ty)
  const defaults = spec?.defaults ? JSON.parse(JSON.stringify(spec.defaults)) : { name: '' }
  theory.value.content.push({ ty, _uid: nextUid(), ...defaults })
  const idx = theory.value.content.length - 1
  editFeedback.value = null
  editing.value = idx
  proving.value = -1
  selected.value = idx
  toast({ type: 'OK', data: `Added ${typeLabel(ty)}` })
}

const remove_item = async (index) => {
  const item = theory.value.content[index]
  if (!confirm(`Delete "${item.name || typeLabel(item.ty)}"?`)) return
  theory.value.content.splice(index, 1)
  close_edit()
  proving.value = -1
  if (await persist()) { await reload_file(); toast({ type: 'OK', data: 'Deleted' }) }
}

const close_edit = () => { editing.value = -1; editFeedback.value = null; edit_ref = null }
const toggle_edit = (index) => {
  if (editing.value === index) close_edit()
  else { edit_ref = null; editFeedback.value = null; editing.value = index; proving.value = -1; selected.value = index }
}

const buildCheckReq = (index, data) => {
  const old_item = theory.value.content[index]
  const req = { filename: filename.value, line_length: 80, item: data }
  if (old_item._from_disk) {
    req.limit_index = index
    req.limit_ty = old_item.ty
    req.limit_name = old_item.name
  }
  return req
}

const check_item = async (index) => {
  if (!edit_ref) return
  try {
    const res = await api.post('/check-modify', buildCheckReq(index, edit_ref.getData()))
    const result = res.data.item
    if (result.error) {
      const msg = `${result.error.err_type}: ${result.error.err_str}`
      editFeedback.value = { ok: false, text: msg }
      toast({ type: 'error', data: msg })
    } else {
      if (result.ext !== undefined) theory.value.content[index].ext = result.ext
      editFeedback.value = { ok: true, text: 'Check passed.' }
      toast({ type: 'OK', data: 'Check passed' })
    }
  } catch (e) {
    const msg = 'Check failed: ' + (e.message || 'server error')
    editFeedback.value = { ok: false, text: msg }
    toast({ type: 'error', data: msg })
  }
}

const save_item = async (index) => {
  if (!edit_ref) return
  const data = edit_ref.getData()
  if (!data.name) {
    editFeedback.value = { ok: false, text: 'Name is required.' }
    toast({ type: 'error', data: 'Name is required' })
    return
  }
  const old_item = theory.value.content[index]
  saving.value = true
  try {
    const res = await api.post('/check-modify', buildCheckReq(index, data))
    const result = res.data.item
    if (result.error) {
      const msg = `${result.error.err_type}: ${result.error.err_str}`
      editFeedback.value = { ok: false, text: msg }
      toast({ type: 'error', data: msg })
      return
    }
    const updated = stripTransient(result)
    if (old_item.steps && !updated.steps) updated.steps = old_item.steps
    updated._from_disk = true
    updated._uid = old_item._uid || nextUid()
    theory.value.content[index] = updated
    if (await persist()) {
      await reload_file()
      close_edit()
      toast({ type: 'OK', data: `Saved "${updated.name}"` })
    }
  } catch (e) {
    const msg = 'Save failed: ' + (e.message || 'server error')
    editFeedback.value = { ok: false, text: msg }
    toast({ type: 'error', data: msg })
  } finally { saving.value = false }
}

const toggle_prove = (index) => {
  if (proving.value === index) { proving.value = -1; proving_item.value = null; proof_area_ref = null; open_goals.value = [] }
  else { proving.value = index; proving_item.value = theory.value.content[index]; close_edit(); metaOpen.value = false; selected.value = index }
}

const save_proof = async (index, steps) => {
  theory.value.content[index].steps = steps
  if (await persist()) {
    await reload_file()
    if (theory.value?.content[index]) proving_item.value = theory.value.content[index]
    try {
      const resp = await api.post('/validate-theory', withTrust({ filename: filename.value, force: false }))
      thm_status.value = resp.data.statuses
      thm_errors.value = resp.data.errors || {}
    } catch (e) {}
    toast({ type: 'OK', data: 'Proof saved' })
  }
}

const validate_all = async (force = false) => {
  if (!filename.value) return
  validating.value = true
  try {
    const resp = await api.post('/validate-theory', withTrust({ filename: filename.value, force }))
    thm_status.value = resp.data.statuses
    thm_errors.value = resp.data.errors || {}
    const d = resp.data
    toast({ type: d.failed ? 'error' : 'OK', data: `Valid: ${d.valid} | Axiom: ${d.axiom} | Unproved: ${d.unproved} | Failed: ${d.failed} | Total: ${d.total}` })
  } catch (e) { toast({ type: 'error', data: 'Validation failed' }) }
  finally { validating.value = false }
}

const compute_thm_status = async () => {
  try {
    const resp = await fetch('/api/theory-status')
    if (resp.ok) {
      const cached = await resp.json()
      if (Object.keys(cached).length > 0) {
        thm_status.value = cached
        for (const item of theory.value.content) {
          if (!(item.name in thm_status.value)) thm_status.value[item.name] = item.ty === 'thm.ax' ? 'AXIOM' : 'UNPROVED'
        }
        return
      }
    }
  } catch (e) {}
  thm_status.value = {}
  for (const item of theory.value?.content || []) thm_status.value[item.name] = item.ty === 'thm.ax' ? 'AXIOM' : 'UNPROVED'
}

const typeLabel = (ty) => schemaItems.value.find(s => s.ty === ty)?.keyword || ty
const statusIcon = (s) => ({ VALID: '✓', STEP_FAILED: '✗', DEP_FAILED: '⚠', PENDING: '⏳', UNPROVED: '○', AXIOM: '□', DIRTY: '•' }[s] || '')
const statusWord = (s) => ({ VALID: 'valid', STEP_FAILED: 'failed', DEP_FAILED: 'dep err', PENDING: 'pending', UNPROVED: 'unproved', AXIOM: 'axiom', DIRTY: 'dirty' }[s] || '')

const formatDisplay = (d) => !d ? '' : typeof d === 'string' ? d : Array.isArray(d) ? d.map(formatDisplay).join('') : (d.text || '')
const formatVarsDisplay = (v) => !v ? '' : typeof v === 'string'
  ? v.split('\n').map(s => s.trim()).filter(Boolean).join(', ')
  : Array.isArray(v) ? v.map(x => formatDisplay(x).trim()).filter(Boolean).join(', ') : formatDisplay(v)

const asLines = (d) => {
  if (!d) return []
  if (typeof d === 'string') return d.split('\n').filter(Boolean)
  if (!Array.isArray(d)) return []
  const out = []
  let cur = ''
  for (const node of d) {
    if (Array.isArray(node)) out.push(formatDisplay(node))
    else if (typeof node === 'string') node.split('\n').forEach(l => l.trim() && out.push(l))
    else if (node && node.text !== undefined) {
      if (node.text === '\n') { if (cur.trim()) out.push(cur); cur = '' } else cur += node.text
    }
  }
  if (cur.trim()) out.push(cur)
  return out
}
const hasClauseVal = (v) => Array.isArray(v) ? asLines(v).length > 0 : Boolean(v && String(v).trim())
const formatLines = (v) => asLines(v).join(', ')
const proof_goto_step = (idx) => proof_area_ref?.gotoStep?.(idx)

const onDocClick = (e) => { if (addMenuOpen.value && addMenuRef.value && !addMenuRef.value.contains(e.target)) addMenuOpen.value = false }
onMounted(() => { load_files(); document.addEventListener('click', onDocClick) })
onBeforeUnmount(() => document.removeEventListener('click', onDocClick))
</script>

<style scoped>
.editor-container { height: 100vh; display: flex; flex-direction: column; overflow: hidden; background: var(--ph-bg); }
.nav-meta { font-family: var(--ph-font-mono); font-size: 12px; color: #cbd5e1; }
.main-content { flex: 1; display: flex; min-height: 0; overflow: hidden; }
.theory-panel { flex: 1; overflow-y: auto; padding: 14px 18px 28px; min-width: 0; }
.proving-mode .theory-panel { flex: 0 0 31%; padding: 10px 10px 24px; border-right: 1px solid var(--ph-border); }
.theory-body { max-width: 1040px; margin: 0 auto; }
.proving-mode .theory-body { max-width: none; }
.state-view { display: flex; flex-direction: column; align-items: center; justify-content: center; height: 100%; gap: 10px; color: var(--ph-ink-muted); }

/* Toolbar & metadata */
.file-header { background: var(--ph-surface); border: 1px solid var(--ph-border); border-radius: var(--ph-radius); padding: 10px 12px; margin-bottom: 12px; }
.file-toolbar { display: flex; align-items: center; gap: 6px; flex-wrap: wrap; }
.status-line { display: flex; gap: 10px; font-size: 12px; font-weight: 500; margin-left: 6px; }
.st-ok { color: var(--ph-ok); }
.st-info { color: var(--ph-info); }
.st-muted { color: var(--ph-ink-muted); }
.st-err { color: var(--ph-err); }

.add-dropdown { position: relative; }
.add-menu {
  position: absolute; right: 0; top: calc(100% + 4px); width: 230px; z-index: 60;
  background: var(--ph-surface); border: 1px solid var(--ph-border); border-radius: var(--ph-radius);
  box-shadow: 0 6px 18px rgba(15, 23, 42, 0.1); padding: 4px;
}
.add-menu-div { height: 1px; background: var(--ph-border); margin: 4px; }
.add-menu-item {
  width: 100%; display: flex; align-items: center; gap: 8px; padding: 5px 8px;
  border: none; background: transparent; border-radius: 4px; cursor: pointer; font-size: 12.5px; text-align: left; color: var(--ph-ink);
}
.add-menu-item:hover { background: var(--ph-accent-soft); }
.add-kw { font-family: var(--ph-font-mono); font-size: 11px; font-weight: 700; color: var(--ph-kw); min-width: 72px; }

.meta-box { margin-top: 10px; padding-top: 10px; border-top: 1px solid var(--ph-border); }
.meta-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(210px, 1fr)); gap: 7px 14px; }
.meta-cell { display: flex; align-items: center; gap: 8px; min-width: 0; }
.meta-wide { grid-column: 1 / -1; }
.meta-key { font-family: var(--ph-font-mono); font-size: 11.5px; font-weight: 700; color: var(--ph-kw); min-width: 72px; flex-shrink: 0; }
.meta-val { font-family: var(--ph-font-mono); font-weight: 600; font-size: 13px; }
.meta-input { padding: 4px 8px; font-size: 12.5px; }
.meta-actions { margin-top: 8px; display: flex; justify-content: flex-end; }

/* Items sheet */
.items-sheet { background: var(--ph-surface); border: 1px solid var(--ph-border); border-radius: var(--ph-radius); }
.item-wrapper { border-bottom: 1px solid var(--ph-surface-3); }
.item-wrapper:last-child { border-bottom: none; }

.item-block, .item-header-row { position: relative; cursor: pointer; }
.item-block { padding: 6px 12px; }
.item-block:hover, .item-header-row:hover { background: var(--ph-surface-2); }
.item-selected { background: #f4f7ff !important; box-shadow: inset 2px 0 0 var(--ph-accent); }
.item-error { background: #fff7f7 !important; box-shadow: inset 2px 0 0 var(--ph-err); }

.item-header-row { display: flex; align-items: center; gap: 7px; padding: 8px 12px; background: var(--ph-surface-2); }
.hdr-mark { font-family: var(--ph-font-mono); font-weight: 700; color: var(--ph-violet); }
.item-header-text { font-weight: 600; color: var(--ph-ink); flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; }
.hdr-d-0 { font-size: 15.5px; }
.hdr-d-1 { font-size: 14.5px; }
.hdr-d-2 { font-size: 14px; }
.hdr-d-3, .hdr-d-4, .hdr-d-5 { font-size: 13px; color: var(--ph-ink-2); }

.item-row { display: flex; align-items: center; gap: 7px; min-height: 22px; }
.item-idx { font-family: var(--ph-font-mono); font-size: 11px; color: var(--ph-ink-subtle); min-width: 20px; text-align: right; flex-shrink: 0; }
.item-type { font-family: var(--ph-font-mono); font-size: 11px; font-weight: 700; color: var(--ph-kw); text-transform: uppercase; min-width: 62px; flex-shrink: 0; }
.item-name { font-family: var(--ph-font-mono); font-size: 13px; font-weight: 700; color: var(--ph-ink); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.item-tag { font-family: var(--ph-font-mono); font-size: 10.5px; padding: 0 5px; border-radius: 3px; background: var(--ph-surface-3); color: var(--ph-ink-2); flex-shrink: 0; }
.item-tag-warn { background: var(--ph-warn-bg); color: var(--ph-warn); }
.item-status { font-size: 11.5px; font-weight: 600; flex-shrink: 0; margin-left: 2px; }
.proving-mode .status-word { display: none; }
.status-valid { color: var(--ph-ok); }
.status-step_failed { color: var(--ph-err); }
.status-dep_failed, .status-dirty { color: var(--ph-warn); }
.status-pending, .status-unproved { color: var(--ph-ink-subtle); }
.status-axiom { color: var(--ph-info); }

.item-actions { display: inline-flex; align-items: center; gap: 4px; margin-left: auto; flex-shrink: 0; }
.proving-mode .item-actions {
  position: absolute; top: 6px; right: 8px; padding: 2px 4px; border-radius: 4px;
  background: var(--ph-surface); border: 1px solid var(--ph-border);
}

.item-content { margin-left: 48px; margin-top: 3px; font-family: var(--ph-font-mono); font-size: 12.8px; line-height: 1.5; color: var(--ph-ink-2); word-break: break-word; }
.proving-mode .item-content { margin-left: 26px; }
.item-fixes { color: var(--ph-ink-muted); font-size: 12px; }
.item-prop-text { color: var(--ph-ink); }
.item-attrs { color: var(--ph-ink-muted); font-size: 11px; }
.item-clause { color: var(--ph-info); font-size: 12px; margin-left: 8px; }
.item-rule { color: var(--ph-ink-2); font-size: 12px; margin-left: 8px; }
.item-subblock { margin-top: 3px; }
.item-inline-err { margin-top: 4px; padding: 4px 8px; border-radius: 4px; background: var(--ph-err-bg); color: var(--ph-err); font-size: 11.5px; }

/* Inline Edit Section */
.edit-section { background: var(--ph-surface-2); border-top: 1px solid var(--ph-border); border-bottom: 1px solid var(--ph-border); }
.edit-head { display: flex; align-items: center; justify-content: space-between; padding: 8px 14px; border-bottom: 1px solid var(--ph-border); background: var(--ph-surface); }
.edit-title { display: inline-flex; align-items: center; gap: 8px; font-family: var(--ph-font-mono); font-size: 12.5px; font-weight: 600; color: var(--ph-ink); }
.edit-head-right { display: flex; align-items: center; gap: 8px; }
.edit-tip { font-size: 11px; color: var(--ph-ink-subtle); }
.proving-mode .edit-tip { display: none; }
.edit-body { padding: 12px 14px; }
.edit-feedback { margin-top: 10px; padding: 6px 10px; border-radius: 4px; font-family: var(--ph-font-mono); font-size: 12px; word-break: break-word; }
.edit-feedback.ok { background: var(--ph-ok-bg); color: var(--ph-ok); border: 1px solid #bbf7d0; }
.edit-feedback.err { background: var(--ph-err-bg); color: var(--ph-err); border: 1px solid #fecaca; }
.edit-foot { display: flex; align-items: center; justify-content: space-between; padding: 8px 14px; border-top: 1px solid var(--ph-border); background: var(--ph-surface); }
.edit-foot-right { display: flex; gap: 6px; }

/* Proof & History Panes */
.proof-panel { flex: 1 1 49%; display: flex; flex-direction: column; overflow: hidden; min-width: 0; }
.history-panel { flex: 0 0 20%; min-width: 150px; border-left: 1px solid var(--ph-border); display: flex; flex-direction: column; overflow: hidden; }
</style>
