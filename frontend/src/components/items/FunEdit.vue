<template>
  <form>
    <div v-for="(grp, gi) in local.groups" :key="gi" class="fun-group">
      <div class="fun-head">
        <label class="keyword">{{ gi === 0 ? 'fun' : 'and' }}</label>
        <ExpressionEdit v-model="grp.name" min-width="90" single-line/>
        <span class="form-element">::</span>
        <ExpressionEdit v-model="grp.type" min-width="180" single-line/>
        <button v-if="local.groups.length > 1" type="button"
                class="btn btn-sm btn-outline-danger ms-auto"
                @click="remove_group(gi)" title="Remove member">✕</button>
      </div>

      <div class="clauses-box">
        <div v-if="hasClause('measure')" class="clause-row">
          <label class="clause-label">measure</label>
          <ExpressionEdit v-model="grp.measure" min-width="260" placeholder="one per line, e.g. %m n. m"/>
        </div>
        <div v-if="hasClause('relation')" class="clause-row">
          <label class="clause-label">relation</label>
          <ExpressionEdit v-model="grp.relation" min-width="260" single-line placeholder="e.g. %p q. fst p < fst q"/>
        </div>
        <div v-if="hasClause('wf')" class="clause-row">
          <label class="clause-label">wf</label>
          <input class="form-control form-control-sm clause-input" v-model="grp.wf" placeholder="wf lemma name"/>
        </div>
        <div v-if="hasClause('descent')" class="clause-row">
          <label class="clause-label">descent</label>
          <ExpressionEdit v-model="grp.descent" min-width="260" placeholder="descent lemma names (one per line)"/>
        </div>
        <div v-if="hasClause('size_change')" class="clause-row">
          <label class="clause-label">size_change</label>
          <input type="checkbox" :id="'sc-' + uid + '-' + gi" v-model="grp.size_change"/>
          <label :for="'sc-' + uid + '-' + gi" class="ms-1 small text-muted">enable size/measure termination search</label>
        </div>
      </div>

      <div class="mt-2">
        <label class="clause-label mb-1">equations (one per line)</label>
        <ExpressionEdit v-model="grp.rules" min-width="360"/>
      </div>
    </div>

    <div class="mt-2">
      <button type="button" class="btn btn-sm btn-outline-primary" @click="add_group">+ Add mutual function (and)</button>
    </div>

    <pre class="ext-output" v-if="ext">{{ formatExt(ext) }}</pre>
  </form>
</template>

<script setup>
import { reactive, computed } from 'vue'
import ExpressionEdit from '../util/ExpressionEdit.vue'

const props = defineProps({
  item: { type: Object, required: true },
  old_item: { type: Object, default: null },
  ext: { type: [String, Array], default: '' },
  funClauses: { type: Array, default: () => ['measure', 'relation', 'wf', 'descent', 'size_change'] }
})

const source = props.item || props.old_item
const uid = computed(() => source.name || 'fun')
const hasClause = (name) => !props.funClauses || props.funClauses.includes(name)

const toStr = (v) => {
  if (typeof v === 'string') return v
  if (Array.isArray(v)) return v.map(item => (item && item.text) ? item.text : String(item)).join('\n')
  if (v == null) return ''
  return String(v)
}

const rulesToString = (r) => {
  if (typeof r === 'string') return r
  if (Array.isArray(r)) {
    return r.map(rule => {
      if (typeof rule === 'string') return rule
      return toStr(rule.prop || '')
    }).join('\n')
  }
  return ''
}

const unquoteClause = (v) => {
  if (v == null) return ''
  if (typeof v === 'string') {
    const s = v.trim()
    return (s.startsWith('"') && s.endsWith('"') && s.length >= 2) ? s.slice(1, -1) : s
  }
  if (Array.isArray(v)) {
    return v.map(unquoteClause).filter(Boolean).join('\n')
  }
  return String(v)
}

const makeGroup = (g) => ({
  name: toStr(g.name),
  type: toStr(g.type),
  rules: rulesToString(g.rules),
  measure: unquoteClause(g.measure),
  relation: unquoteClause(g.relation),
  wf: unquoteClause(g.wf),
  descent: unquoteClause(g.descent),
  size_change: Array.isArray(g.size_change) ? g.size_change.length > 0 : Boolean(g.size_change),
})

const initialGroups = Array.isArray(source.groups) && source.groups.length > 0
  ? source.groups.map(makeGroup)
  : [makeGroup(source)]

const local = reactive({
  groups: initialGroups
})

const add_group = () => {
  local.groups.push(makeGroup({ name: '', type: '', rules: '' }))
}

const remove_group = (idx) => {
  if (local.groups.length > 1) local.groups.splice(idx, 1)
}

const formatExt = (v) => Array.isArray(v) ? v.join('\n') : String(v)

const packGroup = (g) => {
  const out = {
    name: g.name,
    type: g.type,
    rules: g.rules,
  }
  if (g.measure && g.measure.trim()) out.measure = g.measure
  if (g.relation && g.relation.trim()) out.relation = g.relation
  if (g.wf && g.wf.trim()) out.wf = g.wf
  if (g.descent && g.descent.trim()) out.descent = g.descent
  if (g.size_change) out.size_change = true
  return out
}

defineExpose({
  getData: () => {
    if (local.groups.length === 1) {
      return { ty: 'def.ind', ...packGroup(local.groups[0]) }
    }
    return {
      ty: 'def.ind',
      name: local.groups.map(g => g.name.trim()).filter(Boolean).join(' and '),
      groups: local.groups.map(packGroup),
    }
  }
})
</script>

<style scoped>
.fun-group { border: 1px solid #e0e0e0; border-radius: 4px; padding: 8px; margin-bottom: 8px; background: #fff; }
.fun-head { display: flex; align-items: center; gap: 4px; flex-wrap: wrap; }
.keyword { font-weight: bold; color: #006000; margin-right: 4px; }
.form-element { margin: 0 3px; font-family: Consolas, monospace; }
.clauses-box { margin-top: 6px; padding: 6px 8px; background: #f8f9fa; border-radius: 4px; display: flex; flex-direction: column; gap: 4px; }
.clause-row { display: flex; align-items: center; gap: 6px; flex-wrap: wrap; }
.clause-label { font-size: 11px; font-weight: 600; color: #555; min-width: 72px; font-family: Consolas, monospace; }
.clause-input { width: 240px; font-family: Consolas, monospace; font-size: 12px; }
.ext-output { margin-top: 6px; padding: 6px; background: #f5f5f5; border: 1px solid #ddd; font-size: 12px; font-family: Consolas, monospace; max-height: 220px; overflow-y: auto; }
</style>
