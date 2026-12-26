<template>
  <form>
    <span>
      <label class="keyword">{{local.ty === 'thm.ax' ? 'axiom' : 'theorem'}}</label>
      <ExpressionEdit v-model="local.name" single-line/>
    </span>
    <div style="margin-top:5px">
      <label class="keyword">fixes</label>
      <ExpressionEdit v-model="local.vars"/>
    </div>
    <div style="margin-top:5px">
      <label class="keyword">shows</label>
      <ExpressionEdit v-model="local.prop"/>
    </div>
    <div style="margin-top:10px" v-if="attrList.length > 0">
      <span v-for="attr in attrList" :key="attr.name" class="hint-element" :title="attr.title || attr.name">
        <input type="checkbox" :id="'thm-' + attr.name + '-' + id" :value="attr.name"
               v-model="local.attributes">
        <label :for="'thm-' + attr.name + '-' + id">{{ attr.label || attr.name }}</label>
      </span>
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
  attributeOptions: { type: Array, default: () => [] }
})

const source = props.item || props.old_item

const varsToString = (v) => {
  if (typeof v === 'string') return v
  if (v && typeof v === 'object') {
    return Object.entries(v).map(([name, type]) => name + ' :: ' + type).join('\n')
  }
  return ''
}

const varsToDict = (s) => {
  if (!s || typeof s !== 'string') return {}
  const result = {}
  for (const line of s.split('\n')) {
    const trimmed = line.trim()
    if (!trimmed) continue
    const idx = trimmed.indexOf('::')
    if (idx > 0) {
      result[trimmed.slice(0, idx).trim()] = trimmed.slice(idx + 2).trim()
    }
  }
  return result
}

const toStr = (v) => {
  if (typeof v === 'string') return v
  if (Array.isArray(v)) return v.map(item => (item && item.text) ? item.text : String(item)).join('\n')
  if (v == null) return ''
  return String(v)
}

const local = reactive({
  ty: source.ty || 'thm',
  name: toStr(source.name),
  vars: varsToString(source.vars),
  prop: toStr(source.prop),
  attributes: Array.isArray(source.attributes) ? [...source.attributes] : []
})

const id = computed(() => (source.ty || 'thm') + '.' + (source.name || ''))
const attrList = computed(() => props.attributeOptions)
const formatExt = (v) => Array.isArray(v) ? v.join('\n') : String(v)

defineExpose({
  getData: () => {
    const d = JSON.parse(JSON.stringify(local))
    d.vars = varsToDict(d.vars)
    return d
  }
})
</script>

<style scoped>
.keyword { font-weight: bold; color: #006000; margin-right: 5px; }
.hint-element { margin-right: 10px; }
.hint-element label { margin-left: 3px; }
.ext-output { margin-top: 6px; padding: 6px; background: #f5f5f5; border: 1px solid #ddd; font-size: 12px; font-family: Consolas, monospace; }
</style>
