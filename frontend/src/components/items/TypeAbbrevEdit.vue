<template>
  <form class="ph-edit-form" @submit.prevent>
    <div class="ph-edit-grid">
      <div class="ph-field">
        <label class="ph-field-label"><span class="ph-kw-tag">typeabbrev</span> Name</label>
        <input class="ph-input" v-model="local.name" placeholder="synonym name" spellcheck="false" />
      </div>
      <div class="ph-field">
        <label class="ph-field-label"><span class="ph-kw-tag">args</span> Parameters</label>
        <input class="ph-input" v-model="local.args_str" placeholder="'a, 'b" spellcheck="false" />
      </div>
    </div>
    <div class="ph-field">
      <label class="ph-field-label"><span class="ph-kw-tag">=</span> Definition</label>
      <ExpressionEdit v-model="local.def" block single-line />
    </div>
    <div class="ph-hint-box">Names an existing type expression; introduces no new type or axioms.</div>
  </form>
</template>

<script setup>
import { reactive } from 'vue'
import { formatArgs, parseArgs, toStr } from '../../utils/itemEdit'
import ExpressionEdit from '../util/ExpressionEdit.vue'

const props = defineProps({ item: { type: Object, required: true } })
const local = reactive({
  name: toStr(props.item.name),
  args_str: formatArgs(props.item.args),
  def: toStr(props.item.def)
})

defineExpose({
  getData: () => ({ ty: 'type.abbrev', name: local.name, args: parseArgs(local.args_str), def: local.def })
})
</script>
