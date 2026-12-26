<template>
  <form>
    <span>
      <label class="keyword">inductive</label>
      <ExpressionEdit v-model="local.name" min-width="80" single-line/>
      <span class="form-element">::</span>
      <ExpressionEdit v-model="local.type" min-width="180" single-line/>
      <label class="keyword" style="margin-left:10px">where</label>
    </span>
    <div style="margin-top:4px">
      <ExpressionEdit v-model="local.rules" min-width="340"/>
    </div>
    <div class="hint">One introduction rule per line: <code>rule_name: prop</code></div>
    <pre class="ext-output" v-if="ext">{{ formatExt(ext) }}</pre>
  </form>
</template>

<script setup>
import { reactive } from 'vue'
import ExpressionEdit from '../util/ExpressionEdit.vue'

const props = defineProps({
  item: { type: Object, required: true },
  old_item: { type: Object, default: null },
  ext: { type: [String, Array], default: '' }
})

const source = props.item || props.old_item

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
      if (rule.name) return rule.name + ': ' + toStr(rule.prop || '')
      return toStr(rule.prop || '')
    }).join('\n')
  }
  return ''
}

const local = reactive({
  name: toStr(source.name),
  type: toStr(source.type),
  rules: rulesToString(source.rules)
})

const formatExt = (v) => Array.isArray(v) ? v.join('\n') : String(v)

defineExpose({
  getData: () => ({
    ty: 'def.pred',
    name: local.name,
    type: local.type,
    rules: local.rules
  })
})
</script>

<style scoped>
.keyword { font-weight: bold; color: #006000; margin-right: 5px; }
.form-element { margin: 0 3px; font-family: Consolas, monospace; }
.hint { font-size: 11px; color: #888; margin-top: 4px; }
code { font-family: Consolas, monospace; }
.ext-output { margin-top: 5px; padding: 5px; background: #f5f5f5; border: 1px solid #ddd; font-size: 12px; font-family: Consolas, monospace; }
</style>
