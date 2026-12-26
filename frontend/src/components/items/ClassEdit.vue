<template>
  <form>
    <div class="crow">
      <label class="keyword">class</label>
      <input class="form-control form-control-sm d-inline-block ms-1" style="width:180px"
             v-model="local.name" placeholder="class name"/>
      <span class="form-element">=</span>
    </div>
    <div class="mt-2">
      <ExpressionEdit v-model="local.body" min-width="320"/>
    </div>
    <div class="hint">
      Declare law predicates as <code>pred (op :: 'a ⇒ ...)</code> separated by commas,
      or leave empty for a lawless marker class (e.g. <code>ord</code>).
    </div>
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

const local = reactive({
  name: typeof props.item.name === 'string' ? props.item.name : '',
  body: typeof props.item.body === 'string' ? props.item.body : ''
})

const formatExt = (v) => Array.isArray(v) ? v.join('\n') : String(v)

defineExpose({
  getData: () => ({
    ty: 'class',
    name: local.name,
    body: local.body
  })
})
</script>

<style scoped>
.keyword { font-weight: bold; color: #006000; margin-right: 5px; }
.form-element { margin: 0 6px; font-family: Consolas, monospace; }
.crow { display: flex; align-items: center; }
.hint { font-size: 11px; color: #888; margin-top: 4px; }
code { font-family: Consolas, monospace; }
.ext-output { margin-top: 6px; padding: 6px; background: #f5f5f5; border: 1px solid #ddd; font-size: 12px; font-family: Consolas, monospace; }
</style>
