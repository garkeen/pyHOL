<template>
  <form class="ph-edit-form" @submit.prevent>
    <div class="ph-edit-grid">
      <div class="ph-field">
        <label class="ph-field-label"><span class="ph-kw-tag">header</span> Level</label>
        <div class="hdr-levels" role="radiogroup">
          <button
            v-for="lvl in [0, 1, 2, 3, 4, 5]"
            :key="lvl"
            type="button"
            class="hdr-lvl-btn"
            :class="{ active: local.depth === lvl }"
            @click="local.depth = lvl"
          >H{{ lvl }}</button>
        </div>
      </div>
      <div class="ph-field">
        <label class="ph-field-label">Section Title</label>
        <input class="ph-input ph-input-sans" v-model="local.name" placeholder="Section title" />
      </div>
    </div>
  </form>
</template>

<script setup>
import { reactive } from 'vue'

const props = defineProps({ item: { type: Object, required: true } })
const local = reactive({ depth: props.item.depth || 0, name: props.item.name || '' })

defineExpose({ getData: () => ({ ty: 'header', depth: local.depth, name: local.name }) })
</script>

<style scoped>
.hdr-levels { display: inline-flex; gap: 2px; padding: 2px; background: var(--ph-surface-2); border: 1px solid var(--ph-border); border-radius: 5px; width: fit-content; }
.hdr-lvl-btn { border: none; background: transparent; color: var(--ph-ink-muted); font-family: var(--ph-font-mono); font-size: 12px; font-weight: 600; padding: 3px 9px; border-radius: 4px; cursor: pointer; }
.hdr-lvl-btn:hover { background: var(--ph-surface-3); color: var(--ph-ink); }
.hdr-lvl-btn.active { background: var(--ph-accent); color: #fff; }
</style>
