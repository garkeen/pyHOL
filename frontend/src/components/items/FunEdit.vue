<template>
  <form class="ph-edit-form" @submit.prevent>
    <div v-for="(grp, gi) in local.groups" :key="gi" class="ph-group-card">
      <div class="ph-group-header">
        <span class="ph-kw-tag">{{ gi === 0 ? 'fun' : 'and' }}</span>
        <button v-if="local.groups.length > 1" type="button" class="ph-btn ph-btn-xs ph-btn-danger-ghost" @click="remove_group(gi)">
          Remove
        </button>
      </div>

      <div class="ph-edit-grid">
        <div class="ph-field">
          <label class="ph-field-label">Function Name</label>
          <ExpressionEdit v-model="grp.name" block single-line :symbols="false" />
        </div>
        <div class="ph-field">
          <label class="ph-field-label"><span class="ph-kw-tag">::</span> Type</label>
          <ExpressionEdit v-model="grp.type" block single-line />
        </div>
      </div>

      <div v-if="hasAnySupportedClause" class="ph-clause-panel">
        <button type="button" class="ph-clause-toggle" @click="grp.showClauses = !grp.showClauses">
          <span>
            Termination clauses
            <span v-if="activeClauseCount(grp) > 0" class="fun-clause-cnt">({{ activeClauseCount(grp) }})</span>
          </span>
          <span>{{ grp.showClauses ? '▾' : '▸' }}</span>
        </button>

        <div v-if="grp.showClauses" class="ph-clause-grid">
          <div v-if="hasClause('measure')" class="ph-field">
            <label class="ph-field-label"><span class="ph-kw-tag">measure</span></label>
            <ExpressionEdit v-model="grp.measure" block placeholder="e.g. %m n. m" />
          </div>
          <div v-if="hasClause('relation')" class="ph-field">
            <label class="ph-field-label"><span class="ph-kw-tag">relation</span></label>
            <ExpressionEdit v-model="grp.relation" block single-line placeholder="e.g. %p q. fst p < fst q" />
          </div>
          <div v-if="hasClause('wf')" class="ph-field">
            <label class="ph-field-label"><span class="ph-kw-tag">wf</span></label>
            <input class="ph-input" v-model="grp.wf" placeholder="wf lemma name" spellcheck="false" />
          </div>
          <div v-if="hasClause('descent')" class="ph-field">
            <label class="ph-field-label"><span class="ph-kw-tag">descent</span></label>
            <ExpressionEdit v-model="grp.descent" block placeholder="descent lemmas (one per line)" />
          </div>
          <label v-if="hasClause('size_change')" class="ph-check-row fun-sc">
            <input type="checkbox" v-model="grp.size_change" />
            <code>size_change</code>
            <span>enable size/measure termination search</span>
          </label>
        </div>
      </div>

      <div class="ph-field">
        <label class="ph-field-label"><span class="ph-kw-tag">equations</span> (one per line)</label>
        <ExpressionEdit v-model="grp.rules" block />
      </div>
    </div>

    <div>
      <button type="button" class="ph-btn ph-btn-sm" @click="add_group">+ Add mutual function (and)</button>
    </div>
    <ExtPreview :ext="ext" />
  </form>
</template>

<script setup>
import { reactive, computed } from 'vue'
import { toStr } from '../../utils/itemEdit'
import ExpressionEdit from '../util/ExpressionEdit.vue'
import ExtPreview from './ExtPreview.vue'

const props = defineProps({
  item: { type: Object, required: true },
  old_item: { type: Object, default: null },
  ext: { type: [String, Array], default: '' },
  funClauses: { type: Array, default: () => ['measure', 'relation', 'wf', 'descent', 'size_change'] }
})

const source = props.item || props.old_item
const hasClause = (name) => !props.funClauses || props.funClauses.includes(name)
const hasAnySupportedClause = computed(() =>
  ['measure', 'relation', 'wf', 'descent', 'size_change'].some(hasClause)
)

const rulesToString = (r) => {
  if (typeof r === 'string') return r
  if (Array.isArray(r)) return r.map(rule => typeof rule === 'string' ? rule : toStr(rule.prop || '')).join('\n')
  return ''
}

const unquoteClause = (v) => {
  if (v == null) return ''
  if (typeof v === 'string') {
    const s = v.trim()
    return (s.startsWith('"') && s.endsWith('"') && s.length >= 2) ? s.slice(1, -1) : s
  }
  return Array.isArray(v) ? v.map(unquoteClause).filter(Boolean).join('\n') : String(v)
}

const activeClauseCount = (g) => {
  let n = 0
  if (g.measure && g.measure.trim()) n++
  if (g.relation && g.relation.trim()) n++
  if (g.wf && g.wf.trim()) n++
  if (g.descent && g.descent.trim()) n++
  if (g.size_change) n++
  return n
}

const makeGroup = (g) => {
  const grp = {
    name: toStr(g.name),
    type: toStr(g.type),
    rules: rulesToString(g.rules),
    measure: unquoteClause(g.measure),
    relation: unquoteClause(g.relation),
    wf: unquoteClause(g.wf),
    descent: unquoteClause(g.descent),
    size_change: Array.isArray(g.size_change) ? g.size_change.length > 0 : Boolean(g.size_change),
    showClauses: false,
  }
  grp.showClauses = activeClauseCount(grp) > 0
  return grp
}

const local = reactive({
  groups: Array.isArray(source.groups) && source.groups.length > 0
    ? source.groups.map(makeGroup)
    : [makeGroup(source)]
})

const add_group = () => local.groups.push(makeGroup({ name: '', type: '', rules: '' }))
const remove_group = (idx) => { if (local.groups.length > 1) local.groups.splice(idx, 1) }

const packGroup = (g) => {
  const out = { name: g.name, type: g.type, rules: g.rules }
  if (g.measure && g.measure.trim()) out.measure = g.measure
  if (g.relation && g.relation.trim()) out.relation = g.relation
  if (g.wf && g.wf.trim()) out.wf = g.wf
  if (g.descent && g.descent.trim()) out.descent = g.descent
  if (g.size_change) out.size_change = true
  return out
}

defineExpose({
  getData: () => local.groups.length === 1
    ? { ty: 'def.ind', ...packGroup(local.groups[0]) }
    : { ty: 'def.ind', name: local.groups.map(g => g.name.trim()).filter(Boolean).join(' and '), groups: local.groups.map(packGroup) }
})
</script>

<style scoped>
.fun-clause-cnt { color: var(--ph-accent); font-family: var(--ph-font-mono); margin-left: 4px; }
.fun-sc { grid-column: 1 / -1; }
</style>
