<template>
  <div>
    <span>
      <label class="keyword">type</label>
      <input class="form-control form-control-sm d-inline-block ms-2" style="width:200px" v-model="local.name" placeholder="type name"/>
      <label class="keyword ms-2">args</label>
      <input class="form-control form-control-sm d-inline-block ms-2" style="width:200px" v-model="local.args_str" placeholder="'a, 'b"/>
    </span>
    <pre class="ext-output" v-if="ext">{{ formatExt(ext) }}</pre>
  </div>
</template>

<script setup>
import { reactive } from 'vue'

const props = defineProps({
  item: { type: Object, required: true },
  ext: { type: [String, Array], default: '' }
})

const local = reactive({
  name: typeof props.item.name === 'string' ? props.item.name : '',
  args_str: Array.isArray(props.item.args) ? props.item.args.join(', ') : ''
})

const formatExt = (v) => Array.isArray(v) ? v.join('\n') : String(v)

defineExpose({
  getData: () => ({
    ty: 'type.ax',
    name: local.name,
    args: local.args_str.replace(/,/g, ' ').split(/\s+/).map(s => s.replace(/^'+/, '').trim()).filter(Boolean)
  })
})
</script>

<style scoped>
.keyword { font-weight: bold; color: #006000; margin-right: 5px; }
.ext-output { margin-top: 6px; padding: 6px; background: #f5f5f5; border: 1px solid #ddd; font-size: 12px; font-family: Consolas, monospace; }
</style>
