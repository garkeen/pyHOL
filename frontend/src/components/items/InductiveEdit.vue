<template>
  <form class="ph-edit-form" @submit.prevent>
    <div class="ph-edit-grid">
      <div class="ph-field">
        <label class="ph-field-label"><span class="ph-kw-tag">inductive</span> Name</label>
        <ExpressionEdit v-model="local.name" block single-line :symbols="false" />
      </div>
      <div class="ph-field">
        <label class="ph-field-label"><span class="ph-kw-tag">::</span> Type</label>
        <ExpressionEdit v-model="local.type" block single-line />
      </div>
    </div>

    <div class="ph-field">
      <label class="ph-field-label"><span class="ph-kw-tag">where</span> Rules</label>
      <ExpressionEdit v-model="local.rules" block />
    </div>

    <div class="ph-hint-box">One introduction rule per line: <code>rule_name: prop</code></div>
    <ExtPreview :ext="ext" />
  </form>
</template>

<script setup>
import { reactive } from 'vue'
import { toStr } from '../../utils/itemEdit'
import ExpressionEdit from '../util/ExpressionEdit.vue'
import ExtPreview from './ExtPreview.vue'

const props = defineProps({
  item: { type: Object, required: true },
  old_item: { type: Object, default: null },
  ext: { type: [String, Array], default: '' }
})

const source = props.item || props.old_item
const rulesToString = (r) => {
  if (typeof r === 'string') return r
  if (Array.isArray(r)) {
    return r.map(rule => typeof rule === 'string' ? rule : (rule.name ? rule.name + ': ' : '') + toStr(rule.prop || '')).join('\n')
  }
  return ''
}

const local = reactive({
  name: toStr(source.name),
  type: toStr(source.type),
  rules: rulesToString(source.rules)
})

defineExpose({
  getData: () => ({ ty: 'def.pred', name: local.name, type: local.type, rules: local.rules })
})
</script>
