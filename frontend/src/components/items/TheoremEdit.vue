<template>
  <form class="ph-edit-form" @submit.prevent>
    <div class="ph-field">
      <label class="ph-field-label">
        <span class="ph-kw-tag">{{ local.ty === 'thm.ax' ? 'axiom' : 'theorem' }}</span> Name
      </label>
      <ExpressionEdit v-model="local.name" block single-line :symbols="false" />
    </div>

    <div class="ph-field">
      <div class="ph-field-head">
        <label class="ph-field-label"><span class="ph-kw-tag">fixes</span> Variables</label>
        <div class="thm-vars-tools">
          <button v-if="!rawVarsMode" type="button" class="ph-btn ph-btn-xs" @click="addVarRow">+ Add var</button>
          <button type="button" class="ph-btn ph-btn-xs" @click="toggleRawVars">
            {{ rawVarsMode ? 'Table' : 'Raw' }}
          </button>
        </div>
      </div>

      <ExpressionEdit v-if="rawVarsMode" v-model="local.vars" block placeholder="x :: nat" />
      <div v-else class="thm-vars-table">
        <div v-if="varRows.length === 0" class="thm-vars-empty">No fixed variables.</div>
        <div v-for="(row, ri) in varRows" :key="ri" class="thm-var-row">
          <input v-model="row.name" class="ph-input" placeholder="name" spellcheck="false" @input="syncRowsToText" />
          <span class="thm-var-sep">::</span>
          <input v-model="row.type" class="ph-input" placeholder="type" spellcheck="false" @input="syncRowsToText" />
          <button type="button" class="ph-btn ph-btn-xs ph-btn-danger-ghost" @click="removeVarRow(ri)" title="Remove">✕</button>
        </div>
      </div>
    </div>

    <div class="ph-field">
      <label class="ph-field-label"><span class="ph-kw-tag">shows</span> Proposition</label>
      <ExpressionEdit v-model="local.prop" block />
    </div>

    <div v-if="attributeOptions.length > 0" class="ph-field">
      <label class="ph-field-label">Attributes</label>
      <div class="ph-attr-chips">
        <label
          v-for="attr in attributeOptions"
          :key="attr.name"
          class="ph-attr-chip"
          :class="{ active: local.attributes.includes(attr.name) }"
          :title="attr.title || attr.name"
        >
          <input type="checkbox" :value="attr.name" v-model="local.attributes" />
          <span v-if="local.attributes.includes(attr.name)">✓</span>
          <span>{{ attr.label || attr.name }}</span>
        </label>
      </div>
    </div>

    <ExtPreview :ext="ext" />
  </form>
</template>

<script setup>
import { ref, reactive } from 'vue'
import { toStr } from '../../utils/itemEdit'
import ExpressionEdit from '../util/ExpressionEdit.vue'
import ExtPreview from './ExtPreview.vue'

const props = defineProps({
  item: { type: Object, required: true },
  old_item: { type: Object, default: null },
  ext: { type: [String, Array], default: '' },
  attributeOptions: { type: Array, default: () => [] }
})

const source = props.item || props.old_item

const varsToString = (v) => {
  if (typeof v === 'string') return v
  if (v && typeof v === 'object') return Object.entries(v).map(([n, t]) => n + ' :: ' + t).join('\n')
  return ''
}

const varsToRows = (s) => {
  if (!s || typeof s !== 'string') return []
  return s.split('\n').map(l => l.trim()).filter(Boolean).map(line => {
    const idx = line.indexOf('::')
    return idx > 0
      ? { name: line.slice(0, idx).trim(), type: line.slice(idx + 2).trim() }
      : { name: line, type: '' }
  })
}

const varsToDict = (s) => {
  if (!s || typeof s !== 'string') return {}
  const result = {}
  for (const line of s.split('\n')) {
    const t = line.trim()
    const idx = t.indexOf('::')
    if (t && idx > 0) result[t.slice(0, idx).trim()] = t.slice(idx + 2).trim()
  }
  return result
}

const initialVars = varsToString(source.vars)
const local = reactive({
  ty: source.ty || 'thm',
  name: toStr(source.name),
  vars: initialVars,
  prop: toStr(source.prop),
  attributes: Array.isArray(source.attributes) ? [...source.attributes] : []
})

const varRows = ref(varsToRows(initialVars))
const rawVarsMode = ref(false)

const syncRowsToText = () => {
  local.vars = varRows.value
    .filter(r => r.name.trim() || r.type.trim())
    .map(r => `${r.name.trim()} :: ${r.type.trim()}`)
    .join('\n')
}
const addVarRow = () => varRows.value.push({ name: '', type: '' })
const removeVarRow = (ri) => { varRows.value.splice(ri, 1); syncRowsToText() }
const toggleRawVars = () => {
  if (rawVarsMode.value) { varRows.value = varsToRows(local.vars); rawVarsMode.value = false }
  else { syncRowsToText(); rawVarsMode.value = true }
}

defineExpose({
  getData: () => {
    if (!rawVarsMode.value) syncRowsToText()
    const d = JSON.parse(JSON.stringify(local))
    d.vars = varsToDict(d.vars)
    return d
  }
})
</script>

<style scoped>
.thm-vars-tools { display: inline-flex; gap: 6px; }
.thm-vars-table {
  background: var(--ph-surface);
  border: 1px solid var(--ph-border);
  border-radius: 5px;
  padding: 6px 8px;
  display: flex;
  flex-direction: column;
  gap: 5px;
}
.thm-vars-empty { font-size: 12px; color: var(--ph-ink-subtle); }
.thm-var-row { display: grid; grid-template-columns: 0.7fr auto 1.3fr auto; align-items: center; gap: 6px; }
.thm-var-sep { font-family: var(--ph-font-mono); font-size: 12px; color: var(--ph-ink-muted); }
</style>
