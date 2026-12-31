<template>
  <div class="sp-panel" @keydown.esc.stop="emit('close')">
    <div class="sp-head">
      <span class="sp-title">Pick <code>loc</code> on {{ targetLabel }} #{{ targetSid }}</span>
      <span v-if="nodeCount > 0" class="sp-meta">{{ nodeCount }} nodes{{ truncated ? ' (truncated)' : '' }}</span>
      <span class="sp-loc-badge">loc = <code>"{{ modelValue }}"</code></span>
      <div class="sp-head-actions">
        <button
          v-if="!loading && ast"
          type="button"
          class="ph-btn ph-btn-xs"
          :disabled="suggesting"
          title="Search hint_rewrite theorems only for the currently selected subterm"
          @click="fetchSuggestions"
        >{{ suggesting ? 'Searching...' : 'Suggest here' }}</button>
        <button type="button" class="ph-btn ph-btn-xs ph-btn-ghost" @click="emit('close')" title="Done / Close (Esc)">Done</button>
      </div>
    </div>

    <div v-if="loading" class="sp-msg">Loading AST for #{{ targetSid }}...</div>
    <div v-else-if="error" class="sp-msg sp-err">{{ error }}</div>
    <template v-else-if="ast">
      <div class="sp-expr">
        <SubtermNode
          :node="ast"
          :depth="0"
          :selected-loc="modelValue"
          :hover-loc="hoverLoc"
          :collapse-depth="collapseDepth"
          :expanded-locs="expandedLocs"
          @hover="hoverLoc = $event"
          @select="selectLoc"
          @expand="expandLoc"
        />
      </div>

      <div v-if="breadcrumbs.length > 0" class="sp-breadcrumbs">
        <span class="sp-bc-lbl">Scope:</span>
        <template v-for="(node, i) in breadcrumbs" :key="node.loc + ':' + i">
          <span v-if="i > 0" class="sp-bc-sep">›</span>
          <button
            type="button"
            class="sp-bc-btn"
            :class="{ active: node.loc === modelValue }"
            :title="'loc=' + (node.loc || '(root)')"
            @click="selectLoc(node.loc)"
          >{{ truncateText(node.text, 28) }}</button>
        </template>
      </div>

      <div v-if="truncated" class="sp-warn">
        Term exceeded node cap; deeper subtrees are collapsed as leaves. Type <code>loc</code> manually if needed.
      </div>

      <div v-if="suggestions !== null" class="sp-sugs">
        <div v-if="suggestions.length === 0" class="sp-msg">No <code>hint_rewrite</code> rule matched at <code>loc="{{ suggestLoc }}"</code>.</div>
        <button
          v-for="(s, i) in suggestions"
          :key="s.theorem + ':' + s.sym + ':' + i"
          type="button"
          class="sp-sug-item"
          @click="emit('pick-rule', { theorem: s.theorem, sym: s.sym, loc: suggestLoc })"
        >
          <span class="sp-sug-name">{{ s.theorem }}<span v-if="s.sym === 'true'" class="sp-sug-sym"> (sym)</span></span>
          <span class="sp-sug-rhs">⇒ {{ s._sub_rhs }}</span>
        </button>
      </div>
    </template>
  </div>
</template>

<script setup>
import { ref, computed, watch } from 'vue'
import api from '../../api'
import SubtermNode from './SubtermNode.vue'

const props = defineProps({
  modelValue: { type: String, default: '' },
  ast: { type: Object, default: null },
  nodeCount: { type: Number, default: 0 },
  truncated: { type: Boolean, default: false },
  loading: { type: Boolean, default: false },
  error: { type: String, default: '' },
  targetSid: { type: Number, default: null },
  targetLabel: { type: String, default: 'Goal' },
  requestPayload: { type: Object, default: null },
})

const emit = defineEmits(['update:modelValue', 'close', 'pick-rule'])

const hoverLoc = ref(null)
const expandedLocs = ref(new Set())
const suggestions = ref(null)
const suggestLoc = ref('')
const suggesting = ref(false)
let sugSeq = 0

// Automatically fold very deep subtrees on large terms (>80 nodes) so DOM stays fast.
const collapseDepth = computed(() => (props.nodeCount > 80 ? 4 : 99))

const findTrail = (node, targetLoc, trail = []) => {
  if (!node || node.loc === undefined) return null
  const next = [...trail, node]
  if (node.loc === targetLoc) return next
  for (const part of node.parts || []) {
    if (part && part.loc !== undefined) {
      const hit = findTrail(part, targetLoc, next)
      if (hit) return hit
    }
  }
  return null
}

const breadcrumbs = computed(() => {
  if (!props.ast) return []
  return findTrail(props.ast, props.modelValue) || [props.ast]
})

const truncateText = (s, max) => (s && s.length > max ? s.slice(0, max - 1) + '…' : (s || ''))

const selectLoc = (loc) => {
  emit('update:modelValue', loc)
  if (suggestLoc.value !== loc) suggestions.value = null
}

const expandLoc = (loc) => {
  const next = new Set(expandedLocs.value)
  next.add(loc)
  expandedLocs.value = next
}

const fetchSuggestions = async () => {
  if (!props.requestPayload || props.targetSid === null) return
  const seq = ++sugSeq
  const loc = props.modelValue || ''
  suggesting.value = true
  try {
    const res = await api.post('/v2/subterm-rewrites', {
      ...props.requestPayload,
      loc,
    })
    if (seq !== sugSeq) return
    if (res.data.error) {
      suggestions.value = []
    } else {
      suggestLoc.value = loc
      suggestions.value = res.data.results || []
    }
  } catch (e) {
    if (seq === sugSeq) suggestions.value = []
  } finally {
    if (seq === sugSeq) suggesting.value = false
  }
}

watch(() => props.targetSid, () => {
  expandedLocs.value = new Set()
  suggestions.value = null
  suggestLoc.value = ''
})

watch(() => props.modelValue, (loc) => {
  if (suggestLoc.value !== loc) suggestions.value = null
})
</script>

<style scoped>
.sp-panel {
  border: 1px solid var(--ph-border-strong);
  border-radius: 6px;
  background: var(--ph-surface);
  padding: 7px 9px;
  display: flex;
  flex-direction: column;
  gap: 6px;
}
.sp-head { display: flex; align-items: center; flex-wrap: wrap; gap: 6px; font-size: 11.5px; }
.sp-title { font-weight: 600; color: var(--ph-ink-2); }
.sp-title code, .sp-loc-badge code { color: var(--ph-accent); font-weight: 700; }
.sp-meta { color: var(--ph-ink-subtle); font-family: var(--ph-font-mono); font-size: 11px; }
.sp-loc-badge { font-family: var(--ph-font-mono); font-size: 11px; color: var(--ph-ink-muted); }
.sp-head-actions { margin-left: auto; display: flex; gap: 4px; }

.sp-expr {
  font-family: var(--ph-font-mono);
  font-size: 13px;
  line-height: 1.7;
  padding: 6px 8px;
  border-radius: 5px;
  border: 1px solid var(--ph-border);
  background: var(--ph-surface-2);
  overflow-x: auto;
  max-height: 110px;
  overflow-y: auto;
}

.sp-breadcrumbs { display: flex; align-items: center; flex-wrap: wrap; gap: 3px; font-size: 11px; }
.sp-bc-lbl { color: var(--ph-ink-muted); font-weight: 600; margin-right: 2px; }
.sp-bc-sep { color: var(--ph-ink-subtle); }
.sp-bc-btn {
  font-family: var(--ph-font-mono);
  font-size: 11px;
  padding: 1px 6px;
  border-radius: 4px;
  border: 1px solid var(--ph-border);
  background: var(--ph-surface-2);
  color: var(--ph-ink-2);
  cursor: pointer;
}
.sp-bc-btn:hover { border-color: var(--ph-accent); color: var(--ph-accent); }
.sp-bc-btn.active { background: var(--ph-accent); border-color: var(--ph-accent); color: #fff; font-weight: 600; }

.sp-msg { font-size: 11.5px; color: var(--ph-ink-muted); }
.sp-err { color: var(--ph-err); }
.sp-warn { font-size: 11px; color: var(--ph-warn); background: var(--ph-warn-bg); padding: 3px 6px; border-radius: 4px; }

.sp-sugs {
  display: flex; flex-direction: column; gap: 2px;
  border-top: 1px solid var(--ph-border); padding-top: 5px;
  max-height: 110px; overflow-y: auto;
}
.sp-sug-item {
  display: flex; align-items: baseline; flex-wrap: wrap; gap: 6px;
  padding: 2px 6px; border: none; border-radius: 4px; background: transparent;
  cursor: pointer; font-family: var(--ph-font-mono); font-size: 11.5px; text-align: left;
}
.sp-sug-item:hover { background: var(--ph-accent-soft); }
.sp-sug-name { color: var(--ph-accent); font-weight: 600; }
.sp-sug-sym { color: var(--ph-warn); font-weight: 500; }
.sp-sug-rhs { color: var(--ph-ink); }
</style>
