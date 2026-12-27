<template>
  <form class="ph-edit-form" @submit.prevent>
    <div class="ph-edit-grid">
      <div class="ph-field">
        <label class="ph-field-label"><span class="ph-kw-tag">type</span> Name</label>
        <input class="ph-input" v-model="local.name" placeholder="type name" spellcheck="false" />
      </div>
      <div class="ph-field">
        <label class="ph-field-label"><span class="ph-kw-tag">args</span> Parameters</label>
        <input class="ph-input" v-model="local.args_str" placeholder="'a, 'b" spellcheck="false" />
      </div>
    </div>
    <ExtPreview :ext="ext" />
  </form>
</template>

<script setup>
import { reactive } from 'vue'
import { formatArgs, parseArgs } from '../../utils/itemEdit'
import ExtPreview from './ExtPreview.vue'

const props = defineProps({
  item: { type: Object, required: true },
  ext: { type: [String, Array], default: '' }
})

const local = reactive({
  name: typeof props.item.name === 'string' ? props.item.name : '',
  args_str: formatArgs(props.item.args)
})

defineExpose({
  getData: () => ({ ty: 'type.ax', name: local.name, args: parseArgs(local.args_str) })
})
</script>
