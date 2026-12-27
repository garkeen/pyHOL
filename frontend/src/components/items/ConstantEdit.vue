<template>
  <form class="ph-edit-form" @submit.prevent>
    <div class="ph-edit-grid">
      <div class="ph-field">
        <label class="ph-field-label"><span class="ph-kw-tag">constant</span> Name</label>
        <ExpressionEdit v-model="local.name" block single-line :symbols="false" />
      </div>
      <div class="ph-field">
        <label class="ph-field-label"><span class="ph-kw-tag">::</span> Type</label>
        <ExpressionEdit v-model="local.type" block single-line />
      </div>
    </div>
    <label class="ph-check-row">
      <input type="checkbox" v-model="local.overloaded" />
      <code>overloaded</code>
      <span>Allow ad-hoc / typeclass overloading</span>
    </label>
    <ExtPreview :ext="ext" />
  </form>
</template>

<script setup>
import { reactive } from 'vue'
import ExpressionEdit from '../util/ExpressionEdit.vue'
import ExtPreview from './ExtPreview.vue'

const props = defineProps({
  item: { type: Object, required: true },
  old_item: { type: Object, default: null },
  ext: { type: [String, Array], default: '' }
})

const source = props.item || props.old_item
const local = reactive({
  name: typeof source.name === 'string' ? source.name : '',
  type: typeof source.type === 'string' ? source.type : '',
  overloaded: Boolean(source.overloaded)
})

defineExpose({
  getData: () => ({ ty: 'def.ax', name: local.name, type: local.type, overloaded: local.overloaded })
})
</script>
