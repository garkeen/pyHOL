<template>
  <div class="program-ide">
    <AppNavbar>
      <template #left>
        <FileSidebar
          title="Program Files"
          :files="files.map(f => f.name)"
          :active="current"
          :show-create="true"
          @open="load_file"
          @create="new_file"
          @rename="rename_file"
          @delete="delete_file"
        />
      </template>
      <template #right>
        <span v-if="current" class="nav-meta">{{ current }}.imp</span>
        <span v-if="verifying" class="nav-meta">Verifying...</span>
      </template>
    </AppNavbar>

    <div class="main-content" :class="{ 'has-edit-panel': Boolean(panel_prog) }">
      <div ref="programPanelRef" class="program-panel">
        <div v-if="!current" class="empty-state"><p>Select or create a file</p></div>

        <div v-else class="program-body">
          <div class="file-header">
            <div class="file-toolbar">
              <button class="ph-btn ph-btn-sm ph-btn-primary" @click="verify_all" :disabled="verifying">
                {{ verifying ? 'Verifying...' : 'Verify All' }}
              </button>
              <button class="ph-btn ph-btn-sm" @click="save_file_only">Save .imp</button>
              <span v-if="status_msg" class="vc-status-msg" :class="status_err ? 'err' : 'ok'">{{ status_msg }}</span>
              <button class="ph-btn ph-btn-sm ph-btn-success ms-auto" @click="add_program">+ Add Program</button>
            </div>
            <div class="meta-grid">
              <div class="meta-cell">
                <span class="meta-key">theory</span>
                <span class="meta-val">{{ theory_name }}</span>
              </div>
              <div class="meta-cell">
                <label class="meta-key">imports</label>
                <input class="ph-input meta-input" v-model="imports_text" placeholder="comma-separated" />
              </div>
            </div>
          </div>

          <div ref="programsListRef" class="programs-sheet">
            <div
              v-for="(prog, idx) in programs"
              :key="prog._uid || idx"
              :data-drag-index="idx"
              class="program-row ph-hover-host ph-drop-indicator"
              :class="{
                'program-selected': selected === idx,
                'prog-ok': prog_status(prog) === 'ok',
                'prog-bad': prog_status(prog) === 'bad',
                'ph-drag-holding': holdingIndex === idx,
                'ph-drag-source': draggingIndex === idx,
                'ph-drop-before': dropSlot === idx && draggingIndex !== idx && draggingIndex !== idx - 1,
                'ph-drop-after': idx === programs.length - 1 && dropSlot === programs.length && draggingIndex !== programs.length - 1
              }"
              @pointerdown="onItemPointerDown(idx, $event)"
              @click="onProgramClick(idx)"
            >
              <span class="ph-drag-grip" data-drag-handle title="Drag or hold to reorder" aria-hidden="true">⋮⋮</span>
              <span class="prog-status" :title="prog_status_title(prog)">{{ prog_status_icon(prog) }}</span>
              <span class="prog-name">{{ prog.name }}</span>
              <span v-if="program_statuses[prog.name]" class="prog-badge" :class="program_statuses[prog.name] === 'VALID' ? 'ok' : 'warn'">
                {{ program_statuses[prog.name] }}
              </span>
              <span class="prog-specs" v-if="prog.pre || prog.post">
                <span class="prog-spec">{{ prog.pre }}</span>
                <span class="prog-arrow">⇒</span>
                <span class="prog-spec">{{ prog.post }}</span>
              </span>

              <div class="prog-actions ph-hover-actions" @click.stop>
                <button class="ph-btn ph-btn-xs" @click="open_prog(idx)">Edit</button>
                <button class="ph-btn ph-btn-xs ph-btn-danger-ghost" @click="remove_prog(idx)" title="Delete">✕</button>
              </div>
            </div>
          </div>
        </div>
      </div>

      <!-- Right edit & VC panel -->
      <div v-if="panel_prog" class="edit-panel">
        <div class="edit-pane-header">
          <span class="edit-pane-title">Program <code class="prog-name-inline">{{ panel_prog.name }}</code></span>
          <div class="edit-pane-btns">
            <button class="ph-btn ph-btn-sm ph-btn-primary" @click="save_verify" :disabled="verifying">{{ verifying ? 'Verifying...' : 'Verify' }}</button>
            <button class="ph-btn ph-btn-sm ph-btn-ghost" @click="panel_idx = -1" title="Close">✕</button>
          </div>
        </div>

        <div class="edit-scroll">
          <div class="prog-edit">
            <div class="ph-edit-grid">
              <div class="ph-field">
                <label class="ph-field-label">Name</label>
                <input class="ph-input" v-model="panel_prog.name" spellcheck="false" />
              </div>
              <div class="ph-field">
                <label class="ph-field-label">Variables</label>
                <input class="ph-input" v-model="panel_prog.vars_text" placeholder="x: nat, y: nat" spellcheck="false" />
              </div>
              <div class="ph-field">
                <label class="ph-field-label">Precondition</label>
                <input class="ph-input" v-model="panel_prog.pre" spellcheck="false" />
              </div>
              <div class="ph-field">
                <label class="ph-field-label">Postcondition</label>
                <input class="ph-input" v-model="panel_prog.post" spellcheck="false" />
              </div>
            </div>

            <div class="ph-field mt-3">
              <label class="ph-field-label">Body</label>
              <div class="code-editor">
                <pre ref="hlEl" class="code-hl" aria-hidden="true" v-html="bodyHtml"></pre>
                <textarea class="code-input" v-model="panel_prog.body" spellcheck="false" rows="12" @scroll="syncHl"></textarea>
              </div>
            </div>

            <div class="edit-actions">
              <button class="ph-btn ph-btn-sm ph-btn-success" @click="save_edit">Save</button>
              <button class="ph-btn ph-btn-sm ph-btn-ghost" @click="panel_idx = -1">Close</button>
            </div>
          </div>

          <div class="panel-vcs">
            <div class="panel-vc-title">Verification Conditions</div>
            <div v-if="!vcs_by_program[panel_prog.name]?.length" class="vc-empty">No VCs yet, click Verify.</div>
            <div class="vc-sheet" v-else>
              <div
                v-for="vc in vcs_by_program[panel_prog.name]"
                :key="vc.name"
                class="vc-row ph-hover-host"
                :class="vc.proved ? 'vc-ok' : 'vc-bad'"
                @click="prove_vc(vc)"
              >
                <div class="vc-line">
                  <span class="vc-badge">{{ vc.proved ? '✓' : '✗' }}</span>
                  <span class="vc-name">{{ vc.name }}</span>
                  <button class="ph-btn ph-btn-xs vc-prove ph-hover-actions" @click.stop="prove_vc(vc)">
                    {{ vc.proved ? 'Inspect' : 'Prove' }}
                  </button>
                </div>
                <div class="vc-prop">{{ vc.prop }}</div>
              </div>
            </div>
          </div>
        </div>

        <!-- Proof overlay -->
        <div v-if="proving && theorem_item" class="proof-overlay">
          <div class="proof-overlay-header">
            <button class="ph-btn ph-btn-xs" @click="proving = false">←</button>
            <span>Prove <code>{{ proving_vc_name }}</code></span>
            <button class="ph-btn ph-btn-xs ph-btn-ghost ms-auto" @click="proving = false">✕</button>
          </div>
          <div class="proof-overlay-split">
            <div class="proof-overlay-main">
              <ProofArea
                :key="'imp-proof-' + current + '-' + proving_vc_name"
                :theory_name="current"
                :thm_name="proving_vc_name"
                :vars="theorem_item.vars"
                :prop="theorem_item.prop"
                :old_steps="cleanVcSteps(theorem_item.steps)"
                :ref="el => { if (el) proof_area_ref = el }"
                @save-steps="save_proof"
                @set-message="toast"
                @set-context="handle_set_context"
                @query="handle_query"
                @close-prove="proving = false"
              />
            </div>
            <div class="proof-overlay-history">
              <ProofHistory :history="proof_history" :history-idx="proof_history_idx" :open-goals="open_goals" @goto-step="proof_goto_step" />
            </div>
          </div>
        </div>
      </div>
    </div>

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
import { ref, computed, onMounted } from 'vue'
import api from '../api'
import { withTrust } from '../api/trust'
import { useLongPressDrag } from '../composables/useLongPressDrag'
import AppNavbar from '../components/AppNavbar.vue'
import ProofArea from '../components/proof/ProofArea.vue'
import ProofHistory from '../components/proof/ProofHistory.vue'
import ProofQuery from '../components/proof/ProofQuery.vue'
import FileSidebar from '../components/FileSidebar.vue'

const files = ref([])
const current = ref('')
const theory_name = ref('')
const imports_text = ref('')
const programs = ref([])
const panel_idx = ref(-1)
const selected = ref(-1)
const hlEl = ref(null)
const programPanelRef = ref(null)
const programsListRef = ref(null)
const vcs = ref([])
const program_statuses = ref({})
const verifying = ref(false)
const proving = ref(false)
const proving_vc_name = ref('')
const theorem_item = ref(null)
const message = ref(null)
const query = ref(undefined)
const status_msg = ref('')
const status_err = ref(false)
const open_goals = ref([])
const proof_history = ref([])
const proof_history_idx = ref(-1)
let proof_area_ref = null
let toastTimer = null
let uidCounter = 0
const nextUid = () => 'prog_' + (++uidCounter)

const panel_prog = computed(() => (panel_idx.value >= 0 && panel_idx.value < programs.value.length) ? programs.value[panel_idx.value] : null)

const remapIndex = (cur, from, dest) => {
  if (cur < 0) return cur
  if (cur === from) return dest
  if (from < dest && cur > from && cur <= dest) return cur - 1
  if (dest < from && cur >= dest && cur < from) return cur + 1
  return cur
}

const reorder_prog = (from, dest) => {
  if (from === dest || from < 0 || dest < 0 || from >= programs.value.length || dest >= programs.value.length) return
  const [moved] = programs.value.splice(from, 1)
  programs.value.splice(dest, 0, moved)
  selected.value = remapIndex(selected.value, from, dest)
  panel_idx.value = remapIndex(panel_idx.value, from, dest)
}

const { holdingIndex, draggingIndex, dropSlot, onItemPointerDown, consumeClickSuppression } = useLongPressDrag({
  getListElement: () => programsListRef.value,
  getScrollElement: () => programPanelRef.value,
  onReorder: reorder_prog,
})

const onProgramClick = (idx) => { if (!consumeClickSuppression()) open_prog(idx) }

const escHtml = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;')
const HIGHLIGHT_PATTERNS = [
  { re: /\/\/[^\n]*|#[^\n]*/g, cls: 'tok-com', esc: true },
  { re: /\b\d+\b/g, cls: 'tok-num', esc: false },
  { re: /\b(skip|if|then|else|while|for|break|continue|assert|call|new|true|forall)\b/g, cls: 'tok-kw', esc: false },
  { re: /(:=|==|!=|<=|>=|-->|\+\+|--|\+|-|\*|\/|=|<|>|&|\||~|!)/g, cls: 'tok-op', esc: true },
]
const bodyHtml = computed(() => {
  const src = panel_prog.value ? panel_prog.value.body : ''
  const toks = []
  for (const p of HIGHLIGHT_PATTERNS) {
    p.re.lastIndex = 0
    let m
    while ((m = p.re.exec(src))) toks.push({ s: m.index, e: m.index + m[0].length, text: m[0], p })
  }
  toks.sort((a, b) => a.s - b.s || a.e - b.e)
  let out = '', last = 0
  for (const t of toks) {
    if (t.s < last) continue
    out += escHtml(src.slice(last, t.s)) + '<span class="' + t.p.cls + '">' + (t.p.esc ? escHtml(t.text) : t.text) + '</span>'
    last = t.e
  }
  return out + escHtml(src.slice(last)) + '\n'
})
const syncHl = (e) => { if (hlEl.value) { hlEl.value.scrollTop = e.target.scrollTop; hlEl.value.scrollLeft = e.target.scrollLeft } }

const toast = (msg) => {
  message.value = msg
  clearTimeout(toastTimer)
  if (msg && msg.type !== 'error') toastTimer = setTimeout(() => { message.value = null }, 3000)
}

const formatVars = (vars) => vars?.length ? vars.map(v => v[0] + ': ' + v[1]).join(', ') : ''
const parseVarsText = (s) => String(s || '').split(',').map(x => x.trim().split(':').map(y => y.trim())).filter(v => v[0] && v[1])
const cleanVcSteps = (raw) => (raw || []).filter(s => s && s.method_name !== 'sorry')

const vcs_by_program = computed(() => {
  const map = {}
  for (const vc of vcs.value) (map[vc.program] ||= []).push(vc)
  return map
})

const prog_status = (p) => { const vs = vcs_by_program.value[p.name]; return !vs?.length ? 'none' : vs.every(v => v.proved) ? 'ok' : 'bad' }
const prog_status_icon = (p) => ({ ok: '✓', bad: '✗', none: '○' }[prog_status(p)])
const prog_status_title = (p) => {
  const vs = vcs_by_program.value[p.name]
  return !vs?.length ? 'Not verified' : `${vs.filter(v => v.proved).length}/${vs.length} VCs proved`
}

const load_files = async () => {
  try { files.value = (await api.post('/imp-list')).data.files }
  catch (e) { toast({ type: 'error', data: 'Failed to load file list' }) }
}

const load_file = async (name) => {
  if (!name) return
  current.value = name; vcs.value = []; program_statuses.value = {}; proving.value = false; panel_idx.value = -1; status_msg.value = ''
  try {
    const res = await api.post('/imp-load', { name })
    if (!res.data.ok) throw new Error(res.data.error)
    theory_name.value = res.data.theory
    imports_text.value = (res.data.imports || []).join(', ')
    programs.value = res.data.programs.map(p => ({ _uid: nextUid(), name: p.name, vars: p.vars, vars_text: formatVars(p.vars), pre: p.pre, post: p.post, body: p.body }))
    vcs.value = res.data.vcs || []
    program_statuses.value = res.data.program_statuses || {}
    if (vcs.value.length > 0) {
      const green = vcs.value.filter(v => v.proved).length
      status_msg.value = `${vcs.value.length} VCs (${green} proved, ${vcs.value.length - green} to prove)`
      status_err.value = false
    }
    selected.value = programs.value.length > 0 ? 0 : -1
  } catch (e) { toast({ type: 'error', data: 'Failed to load: ' + (e.message || e) }) }
}

const new_file = async () => {
  const name = prompt('New program file name (without .imp):')
  if (!name) return
  theory_name.value = name; imports_text.value = 'hoare'
  programs.value = [{ _uid: nextUid(), name, vars: [['x', 'nat']], vars_text: 'x: nat', pre: 'true', post: 'true', body: 'skip' }]
  current.value = name
  await verify_all(); await load_files()
}

const rename_file = async (oldName) => {
  if (!oldName) return
  const newName = prompt(`Rename file "${oldName}" to:`, oldName)
  if (!newName || newName === oldName) return
  try {
    const res = await api.post('/rename-file', {
      old: oldName.endsWith('.imp') ? oldName : oldName + '.imp',
      new: newName.endsWith('.imp') ? newName : newName + '.imp'
    })
    if (!res.data.ok) { toast({ type: 'error', data: res.data.error || 'Rename failed' }); return }
    await load_files()
    const cleanNew = newName.replace(/\.imp$/, '')
    if (current.value === oldName) await load_file(cleanNew)
    toast({ type: 'OK', data: `Renamed to ${cleanNew}` })
  } catch (e) { toast({ type: 'error', data: 'Rename failed' }) }
}

const delete_file = async (name) => {
  if (!name || !confirm(`Delete file "${name}"? This cannot be undone.`)) return
  try {
    await api.put('/remove-file', { filename: name.endsWith('.imp') ? name : name + '.imp' })
    await load_files()
    if (current.value === name) { current.value = ''; programs.value = []; vcs.value = []; proving.value = false; panel_idx.value = -1 }
    toast({ type: 'OK', data: 'File deleted' })
  } catch (e) { toast({ type: 'error', data: 'Failed to delete file' }) }
}

const open_prog = (idx) => { panel_idx.value = idx; selected.value = idx }
const syncPanelVars = () => { if (panel_prog.value) panel_prog.value.vars = parseVarsText(panel_prog.value.vars_text) }
const progPayload = () => ({
  name: current.value, theory: theory_name.value,
  imports: imports_text.value.split(',').map(s => s.trim()).filter(Boolean),
  programs: programs.value.map(p => ({ name: p.name, vars: p.vars, pre: p.pre, post: p.post, body: p.body })),
})

const save_file_only = async () => {
  if (!current.value) return false
  syncPanelVars()
  try {
    const res = await api.post('/imp-save', progPayload())
    if (!res.data.ok) { toast({ type: 'error', data: res.data.error || 'Save failed' }); return false }
    toast({ type: 'OK', data: `Saved ${current.value}.imp` })
    return true
  } catch (e) { toast({ type: 'error', data: 'Save failed: ' + (e.message || e) }); return false }
}

const save_edit = async () => { syncPanelVars(); await save_file_only() }
const save_verify = async () => { syncPanelVars(); selected.value = panel_idx.value; await verify_all() }

const add_program = () => {
  programs.value.push({ _uid: nextUid(), name: 'prog' + programs.value.length, vars: [['x', 'nat']], vars_text: 'x: nat', pre: 'true', post: 'true', body: 'skip' })
  panel_idx.value = selected.value = programs.value.length - 1
}

const remove_prog = (idx) => {
  programs.value.splice(idx, 1)
  if (panel_idx.value === idx) panel_idx.value = -1
  else if (panel_idx.value > idx) panel_idx.value -= 1
  if (selected.value >= programs.value.length) selected.value = programs.value.length - 1
}

const verify_all = async () => {
  if (!current.value) return
  syncPanelVars(); verifying.value = true; status_msg.value = ''
  try {
    const res = await api.post('/imp-compile', progPayload())
    if (!res.data.ok) { status_msg.value = res.data.error || 'compile failed'; status_err.value = true; return }
    vcs.value = res.data.vcs || []
    const green = vcs.value.filter(v => v.proved).length
    status_msg.value = `${vcs.value.length} VCs (${green} proved, ${vcs.value.length - green} to prove)`
    status_err.value = false
    try {
      const vres = await api.post('/validate-theory', withTrust({ filename: current.value, force: false }))
      const statuses = vres.data.statuses || {}
      for (const vc of vcs.value) if (vc.name in statuses) vc.proved = (statuses[vc.name] === 'VALID')
      const pstat = {}
      for (const p of programs.value) if (p.name in statuses) pstat[p.name] = statuses[p.name]
      program_statuses.value = pstat
    } catch (e) {}
  } catch (e) { status_msg.value = e.message || 'verify failed'; status_err.value = true }
  finally { verifying.value = false }
}

const prove_vc = async (vc) => {
  if (!current.value) return
  try {
    const res = await api.post('/load-json-file', { filename: current.value, line_length: 80 })
    const item = (res.data.content || []).find(it => it.name === vc.name)
    if (!item) { toast({ type: 'error', data: vc.name + ' not found' }); return }
    theorem_item.value = item; proving_vc_name.value = vc.name
    open_goals.value = []; proof_history.value = []; proof_history_idx.value = -1; proving.value = true
  } catch (e) { toast({ type: 'error', data: 'Failed to load: ' + (e.message || e) }) }
}

const save_proof = async (steps) => {
  if (!current.value || !theorem_item.value) return
  const vcName = theorem_item.value.name
  try {
    const res = await api.post('/load-json-file', { filename: current.value, line_length: 80 })
    const content = (res.data.content || []).map(item => {
      const copy = { ...item }
      for (const k of ['_error', '_from_disk', 'display', 'edit', 'ext', 'error', 'fun_error', 'derived_count']) delete copy[k]
      return copy
    })
    const target = content.find(it => it.name === vcName)
    if (!target) throw new Error(vcName + ' not found')
    target.steps = steps
    await api.post('/save-file', {
      filename: current.value,
      content: { name: res.data.name, imports: res.data.imports || [], domains: res.data.domains || [], description: res.data.description || '', content }
    })
    const statuses = (await api.post('/validate-theory', withTrust({ filename: current.value, force: false }))).data.statuses || {}
    const status = statuses[vcName] || 'PENDING'
    const vc = vcs.value.find(v => v.name === vcName)
    if (vc) vc.proved = (status === 'VALID')
    const pstat = { ...program_statuses.value }
    for (const p of programs.value) if (p.name in statuses) pstat[p.name] = statuses[p.name]
    program_statuses.value = pstat
    toast({ type: status === 'VALID' ? 'OK' : 'error', data: vcName + ': ' + status })
  } catch (e) { toast({ type: 'error', data: 'Failed to save: ' + (e.message || e) }) }
}

const handle_set_context = (data) => {
  proof_history.value = data.history || []
  proof_history_idx.value = data.history_idx ?? -1
  open_goals.value = data.open_goals || []
}
const proof_goto_step = (idx) => proof_area_ref?.gotoStep?.(idx)
const handle_query = (q) => { query.value = q }
const handle_query_ok = (vals) => { query.value?.resolve?.(vals); query.value = undefined }
const handle_query_cancel = () => { query.value?.resolve?.(undefined); query.value = undefined }

onMounted(async () => {
  await load_files()
  if (files.value.length > 0) await load_file(files.value[0].name)
})
</script>

<style scoped>
.program-ide { display: flex; flex-direction: column; height: 100vh; background: var(--ph-bg); }
.nav-meta { font-family: var(--ph-font-mono); font-size: 12px; color: #cbd5e1; }
.main-content { display: flex; flex: 1; min-height: 0; }
.program-panel { flex: 1; overflow-y: auto; padding: 14px 16px; min-width: 0; }
.program-body { max-width: 980px; margin: 0 auto; }
.empty-state { display: flex; align-items: center; justify-content: center; height: 100%; color: var(--ph-ink-muted); }

.file-header { background: var(--ph-surface); border: 1px solid var(--ph-border); border-radius: var(--ph-radius); padding: 10px 12px; margin-bottom: 12px; }
.file-toolbar { display: flex; align-items: center; gap: 8px; flex-wrap: wrap; }
.vc-status-msg { font-size: 12px; font-weight: 500; }
.vc-status-msg.ok { color: var(--ph-ok); }
.vc-status-msg.err { color: var(--ph-err); }
.meta-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(200px, 1fr)); gap: 8px 14px; margin-top: 10px; padding-top: 10px; border-top: 1px solid var(--ph-border); }
.meta-cell { display: flex; align-items: center; gap: 8px; }
.meta-key { font-family: var(--ph-font-mono); font-size: 11.5px; font-weight: 700; color: var(--ph-kw); min-width: 60px; }
.meta-val { font-family: var(--ph-font-mono); font-weight: 600; }
.meta-input { padding: 3px 8px; font-size: 12.5px; }

.programs-sheet { background: var(--ph-surface); border: 1px solid var(--ph-border); border-radius: var(--ph-radius); }
.program-row { display: flex; align-items: center; gap: 8px; padding: 7px 12px; border-bottom: 1px solid var(--ph-surface-3); cursor: pointer; font-size: 13px; }
.program-row:last-child { border-bottom: none; }
.program-row:hover { background: var(--ph-surface-2); }
.program-selected { background: #f4f7ff !important; box-shadow: inset 2px 0 0 var(--ph-accent); }
.prog-status { font-size: 13px; flex-shrink: 0; }
.prog-ok .prog-status { color: var(--ph-ok); }
.prog-bad .prog-status { color: var(--ph-err); }
.prog-name { font-weight: 600; font-family: var(--ph-font-mono); min-width: 110px; flex-shrink: 0; }
.prog-badge { font-size: 10.5px; font-family: var(--ph-font-mono); padding: 0 5px; border-radius: 3px; }
.prog-badge.ok { background: var(--ph-ok-bg); color: var(--ph-ok); }
.prog-badge.warn { background: var(--ph-warn-bg); color: var(--ph-warn); }
.prog-specs { display: flex; align-items: center; gap: 6px; min-width: 0; flex: 1; overflow: hidden; font-family: var(--ph-font-mono); font-size: 12px; color: var(--ph-ink-muted); }
.has-edit-panel .prog-specs { display: none; }
.prog-spec { white-space: nowrap; overflow: hidden; text-overflow: ellipsis; max-width: 46%; }
.prog-arrow { color: var(--ph-ink-subtle); flex-shrink: 0; }
.prog-actions { margin-left: auto; display: inline-flex; gap: 4px; flex-shrink: 0; }

.edit-panel { position: relative; flex: 0 0 58%; min-width: 450px; border-left: 1px solid var(--ph-border); display: flex; flex-direction: column; overflow: hidden; background: var(--ph-surface); }
.edit-pane-header { display: flex; align-items: center; justify-content: space-between; padding: 8px 14px; border-bottom: 1px solid var(--ph-border); font-size: 13px; background: var(--ph-surface-2); }
.edit-pane-title { color: var(--ph-ink-2); font-weight: 600; }
.prog-name-inline { color: var(--ph-accent); }
.edit-pane-btns { display: flex; gap: 6px; }
.edit-scroll { flex: 1; overflow-y: auto; }
.prog-edit { padding: 14px; }

.code-editor { position: relative; background: var(--ph-surface); border: 1px solid var(--ph-border-strong); border-radius: 5px; }
.code-editor:focus-within { border-color: var(--ph-accent); }
.code-hl, .code-input { margin: 0; padding: 10px; font-family: var(--ph-font-mono); font-size: 13px; line-height: 1.5; word-break: break-word; white-space: pre-wrap; }
.code-hl { position: absolute; inset: 0; overflow: hidden; color: var(--ph-ink); pointer-events: none; z-index: 0; }
.code-hl ::selection { background: transparent; }
.code-input { position: relative; z-index: 1; display: block; width: 100%; height: 210px; overflow: auto; background: transparent; color: transparent; caret-color: var(--ph-accent); border: none; outline: none; resize: none; }
.code-input::selection { background: rgba(59, 91, 219, 0.2); color: transparent; }
.code-hl :deep(.tok-com) { color: #64748b; font-style: italic; }
.code-hl :deep(.tok-num) { color: #b45309; }
.code-hl :deep(.tok-kw) { color: #3b5bdb; font-weight: 600; }
.code-hl :deep(.tok-op) { color: #9333ea; }
.edit-actions { display: flex; gap: 8px; margin-top: 10px; }

.panel-vcs { border-top: 1px solid var(--ph-border); padding: 12px 14px; background: var(--ph-surface-2); }
.panel-vc-title { font-size: 11.5px; font-weight: 600; text-transform: uppercase; letter-spacing: 0.04em; color: var(--ph-ink-muted); margin-bottom: 8px; }
.vc-empty { color: var(--ph-ink-subtle); font-size: 12px; }
.vc-sheet { background: var(--ph-surface); border: 1px solid var(--ph-border); border-radius: var(--ph-radius); }
.vc-row { padding: 7px 10px; border-bottom: 1px solid var(--ph-surface-3); cursor: pointer; }
.vc-row:last-child { border-bottom: none; }
.vc-row:hover { background: var(--ph-surface-2); }
.vc-line { display: flex; align-items: center; gap: 7px; }
.vc-ok .vc-badge { color: var(--ph-ok); font-weight: 700; }
.vc-bad .vc-badge { color: var(--ph-err); font-weight: 700; }
.vc-name { font-family: var(--ph-font-mono); font-size: 12.5px; font-weight: 600; color: var(--ph-ink); }
.vc-prop { font-family: var(--ph-font-mono); color: var(--ph-ink-2); margin-top: 3px; font-size: 12px; overflow-wrap: anywhere; }
.vc-prove { margin-left: auto; }

.proof-overlay { position: absolute; inset: 0; background: var(--ph-surface); display: flex; flex-direction: column; z-index: 15; }
.proof-overlay-header { display: flex; align-items: center; gap: 8px; padding: 8px 12px; border-bottom: 1px solid var(--ph-border); font-size: 13px; background: var(--ph-surface-2); }
.proof-overlay-split { flex: 1; display: flex; min-height: 0; overflow: hidden; }
.proof-overlay-main { flex: 1; min-width: 0; display: flex; flex-direction: column; overflow: hidden; }
.proof-overlay-history { flex: 0 0 215px; border-left: 1px solid var(--ph-border); overflow: hidden; }
</style>
