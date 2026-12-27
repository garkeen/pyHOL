<template>
  <form class="ph-edit-form" @submit.prevent>
    <div class="ph-edit-grid">
      <div class="ph-field">
        <label class="ph-field-label"><span class="ph-kw-tag">definition</span> Name</label>
        <ExpressionEdit v-model="local.name" block single-line :symbols="false" />
      </div>
      <div class="ph-field">
        <label class="ph-field-label"><span class="ph-kw-tag">::</span> Type</label>
        <ExpressionEdit v-model="local.type" block single-line />
      </div>
    </div>

    <div class="ph-field">
      <label class="ph-field-label"><span class="ph-kw-tag">where</span> Equation</label>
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
import { reactive } from 'vue'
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
const local = reactive({
  ty: source.ty || 'def',
  name: toStr(source.name),
  type: toStr(source.type),
  prop: toStr(source.prop),
  attributes: Array.isArray(source.attributes) ? [...source.attributes] : []
})

defineExpose({
  getData: () => ({ ty: local.ty, name: local.name, type: local.type, prop: local.prop, attributes: local.attributes })
})
</script>
