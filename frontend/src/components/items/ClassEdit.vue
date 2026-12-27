<template>
  <form class="ph-edit-form" @submit.prevent>
    <div class="ph-field">
      <label class="ph-field-label"><span class="ph-kw-tag">class</span> Name</label>
      <input class="ph-input" v-model="local.name" placeholder="class name" spellcheck="false" />
    </div>
    <div class="ph-field">
      <label class="ph-field-label"><span class="ph-kw-tag">=</span> Predicates &amp; Laws</label>
      <ExpressionEdit v-model="local.body" block placeholder="pred (op :: 'a ⇒ ...)" />
    </div>
    <div class="ph-hint-box">Comma-separated <code>pred (op :: type)</code>, or empty for a marker class.</div>
    <ExtPreview :ext="ext" />
  </form>
</template>

<script setup>
import { reactive } from 'vue'
import ExpressionEdit from '../util/ExpressionEdit.vue'
import ExtPreview from './ExtPreview.vue'

const props = defineProps({
  item: { type: Object, required: true },
  ext: { type: [String, Array], default: '' }
})

const local = reactive({
  name: typeof props.item.name === 'string' ? props.item.name : '',
  body: typeof props.item.body === 'string' ? props.item.body : ''
})

defineExpose({
  getData: () => ({ ty: 'class', name: local.name, body: local.body })
})
</script>
