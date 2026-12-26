<template>
  <form>
    <div class="crow">
      <label class="keyword">constant</label>
      <ExpressionEdit v-model="local.name" min-width="80" single-line/>
      <span class="form-element">::</span>
      <ExpressionEdit v-model="local.type" min-width="140" single-line/>
      <span class="ms-3">
        <input type="checkbox" :id="'ovl-' + uid" v-model="local.overloaded"/>
        <label :for="'ovl-' + uid" class="ms-1 small">overloaded</label>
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
  ext: { type: [String, Array], default: '' }
})

const source = props.item || props.old_item
const uid = computed(() => source.name || 'const')

const local = reactive({
  name: typeof source.name === 'string' ? source.name : '',
  type: typeof source.type === 'string' ? source.type : '',
  overloaded: Boolean(source.overloaded)
})

const formatExt = (v) => Array.isArray(v) ? v.join('\n') : String(v)

defineExpose({
  getData: () => ({
    ty: 'def.ax',
    name: local.name,
    type: local.type,
    overloaded: local.overloaded
  })
})
</script>

<style scoped>
.crow { display: flex; align-items: center; flex-wrap: wrap; gap: 4px; }
.keyword { font-weight: bold; color: #006000; margin-right: 5px; }
.form-element { margin: 0 3px; font-family: Consolas, monospace; }
.ext-output { margin-top: 6px; padding: 6px; background: #f5f5f5; border: 1px solid #ddd; font-size: 12px; font-family: Consolas, monospace; }
</style>
