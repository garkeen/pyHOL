<template>
  <div v-if="extText" class="ph-ext-box">
    <div class="ph-ext-head">
      <span>Generated Extension</span>
      <span>{{ extText.split('\n').length }} lines</span>
    </div>
    <pre class="ph-ext-pre">{{ extText }}</pre>
  </div>
</template>

<script setup>
import { computed } from 'vue'

const props = defineProps({ ext: { type: [String, Array], default: '' } })
const extText = computed(() => (!props.ext ? '' : Array.isArray(props.ext) ? props.ext.join('\n') : String(props.ext)))
</script>
