<template>
  <div v-if="query !== undefined" class="pq-form">
    <div v-if="query.desc && (query.desc.thm || query.desc.result)" class="pq-desc">
      <div v-if="query.desc.thm">Thm: <span class="pq-thm">{{ query.desc.thm }}</span></div>
      <div v-if="query.desc.result">{{ query.desc.result }}</div>
    </div>
    <div v-if="query.fields && query.fields.length > 0" class="pq-needs">
      Fill in: <span v-for="(n, i) in query.fields" :key="i" class="pq-hl">{{ n }}</span>
    </div>

    <template v-for="(key, index) in (query.fields || [])" :key="index">
      <div v-if="isList(key)" class="pq-list-field">
        <div class="pq-list-header">
          <label class="ph-field-label"><span class="ph-kw-tag">{{ key }}</span></label>
          <button
            type="button"
            class="ph-btn ph-btn-xs"
            @click="add_item(key)"
            :disabled="listCount(key) && list_vals[key].length >= listCount(key)"
          >+ Add</button>
        </div>
        <div v-for="(v, i) in list_vals[key]" :key="i" class="pq-list-row">
          <span class="pq-idx">{{ i + 1 }}</span>
          <div class="pq-slot"><ExpressionEdit block single-line :symbols="false" v-model="list_vals[key][i]" /></div>
          <button type="button" class="ph-btn ph-btn-xs ph-btn-danger-ghost" @click="remove_item(key, i)" :disabled="list_vals[key].length <= 1">−</button>
        </div>
      </div>

      <div v-else class="ph-field">
        <label class="ph-field-label"><span class="ph-kw-tag">{{ key }}</span></label>
        <ExpressionEdit block single-line v-model="vals[key]" />
      </div>
    </template>

    <div class="pq-buttons">
      <button type="button" class="ph-btn ph-btn-sm ph-btn-ghost" @click="$emit('query-cancel')">Cancel</button>
      <button type="button" class="ph-btn ph-btn-sm ph-btn-primary" @click="handle_ok">OK</button>
    </div>
  </div>
</template>

<script setup>
import { ref, watch } from 'vue'
import ExpressionEdit from '../util/ExpressionEdit.vue'

const props = defineProps({ query: { type: Object, default: undefined } })
const emit = defineEmits(['query-ok', 'query-cancel'])

const vals = ref({})
const list_vals = ref({})

const isList = (key) => Array.isArray(props.query?.list_fields) && props.query.list_fields.includes(key)
const listCount = (key) => props.query?.hints?.[key]?.count
const add_item = (key) => list_vals.value[key].push('')
const remove_item = (key, i) => { if (list_vals.value[key].length > 1) list_vals.value[key].splice(i, 1) }

watch(() => props.query, (q) => {
  if (!q) return
  vals.value = {}
  list_vals.value = {}
  for (const f of q.fields || []) {
    if (isList(f)) {
      const cnt = listCount(f)
      list_vals.value[f] = cnt ? Array(cnt).fill('') : ['']
    } else vals.value[f] = ''
  }
}, { immediate: true })

const handle_ok = () => {
  const result = { ...vals.value }
  for (const k in list_vals.value) {
    result[k] = list_vals.value[k].filter(v => v && v.trim()).join(',')
  }
  emit('query-ok', result)
}
</script>

<style scoped>
.pq-form { display: flex; flex-direction: column; gap: 10px; }
.pq-desc { background: var(--ph-surface-2); border: 1px solid var(--ph-border); border-radius: 5px; padding: 7px 10px; font-family: var(--ph-font-mono); font-size: 12px; }
.pq-thm { color: var(--ph-accent); font-weight: 600; }
.pq-needs { font-size: 12px; color: var(--ph-ink-2); }
.pq-hl { background: var(--ph-warn-bg); border: 1px solid #fde68a; color: var(--ph-warn); border-radius: 3px; padding: 0 5px; margin-right: 4px; font-family: var(--ph-font-mono); }
.pq-list-field { border: 1px solid var(--ph-border); border-radius: 5px; padding: 8px; background: var(--ph-surface-2); display: flex; flex-direction: column; gap: 6px; }
.pq-list-header { display: flex; justify-content: space-between; align-items: center; }
.pq-list-row { display: flex; align-items: center; gap: 6px; }
.pq-slot { flex: 1; min-width: 0; }
.pq-idx { font-family: var(--ph-font-mono); font-size: 11px; color: var(--ph-ink-subtle); min-width: 16px; text-align: right; }
.pq-buttons { display: flex; justify-content: flex-end; gap: 8px; margin-top: 4px; }
</style>
