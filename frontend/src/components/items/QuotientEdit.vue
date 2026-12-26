<template>
  <form>
    <div class="qrow">
      <label class="keyword">quotient</label>
      <input class="form-control form-control-sm d-inline-block ms-2" style="width:140px"
             v-model="local.name" placeholder="new type name"/>
      <span class="form-element">(</span>
      <input class="form-control form-control-sm d-inline-block" style="width:120px"
             v-model="local.abs" placeholder="abs"/>
      <span class="form-element">,</span>
      <input class="form-control form-control-sm d-inline-block" style="width:120px"
             v-model="local.rep" placeholder="rep"/>
      <span class="form-element">)</span>
    </div>
    <div class="qrow">
      <label class="keyword">relation</label>
      <ExpressionEdit v-model="local.rel" min-width="260" single-line/>
    </div>
    <div class="qrow">
      <label class="keyword">domain</label>
      <ExpressionEdit v-model="local.domain" min-width="260" single-line/>
      <span class="hint ms-2">(optional predicate <code>A ⇒ bool</code> for partial quotient)</span>
    </div>
    <div class="hint">
      Relation must have type <code>A ⇒ A ⇒ bool</code>; its type variables fix the arity.
      Annotate it when the type is not inferable, e.g.
      <code>(equals :: 'a ⇒ 'a ⇒ bool)</code> — the parentheses are required.
    </div>
    <div v-if="props.item.type" class="hint">Type: {{ props.item.type }}</div>
    <pre class="ext-output" v-if="ext">{{ formatExt(ext) }}</pre>
  </form>
</template>

<script setup>
import { reactive } from 'vue'
import ExpressionEdit from '../util/ExpressionEdit.vue'

const props = defineProps({
  item: { type: Object, required: true },
  ext: { type: [String, Array], default: '' }
})

const toStr = (v) => {
  if (typeof v === 'string') return v
  if (Array.isArray(v)) return v.map(item => (item && item.text) ? item.text : String(item)).join(' ')
  if (v == null) return ''
  return String(v)
}

const local = reactive({
  name: toStr(props.item.name),
  abs: toStr(props.item.abs),
  rep: toStr(props.item.rep),
  rel: toStr(props.item.rel),
  domain: toStr(props.item.domain)
})

const formatExt = (v) => Array.isArray(v) ? v.join('\n') : String(v)

defineExpose({
  getData: () => {
    const out = {
      ty: 'type.quot',
      name: local.name,
      abs: local.abs,
      rep: local.rep,
      rel: local.rel
    }
    if (local.domain && local.domain.trim()) {
      out.domain = local.domain.trim()
    }
    return out
  }
})
</script>

<style scoped>
.keyword { font-weight: bold; color: #006000; margin-right: 5px; }
.form-element { margin: 0 4px; font-family: Consolas, monospace; }
.qrow { display: flex; align-items: center; gap: 2px; margin-bottom: 6px; flex-wrap: wrap; }
.hint { font-size: 11px; color: #888; margin-top: 4px; }
code { font-family: Consolas, monospace; }
.ext-output { margin-top: 6px; padding: 6px; background: #f5f5f5; border: 1px solid #ddd; font-size: 12px; font-family: Consolas, monospace; }
</style>
