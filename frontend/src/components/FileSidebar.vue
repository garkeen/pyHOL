<template>
  <div class="fs-root">
    <button class="fs-trigger" @click="open = true" :title="'Browse ' + title" aria-label="Files">☰</button>

    <div v-if="open" class="fs-backdrop" @click="open = false"></div>

    <aside v-if="open" class="fs-drawer">
      <div class="fs-header">
        <span class="fs-title">{{ title }} ({{ files.length }})</span>
        <button class="fs-close" @click="open = false" title="Back" aria-label="Back">
          <svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M9 14 4 9l5-5"/><path d="M4 9h10.5a5.5 5.5 0 0 1 0 11H11"/></svg>
        </button>
      </div>

      <div class="fs-controls">
        <input
          v-model="filterText"
          class="ph-input fs-search"
          type="text"
          placeholder="Filter files..."
          spellcheck="false"
        />
        <button v-if="showCreate" class="ph-btn ph-btn-sm ph-btn-primary" @click="open = false; $emit('create')">+ New</button>
      </div>

      <ul class="fs-list">
        <li
          v-for="f in filteredFiles"
          :key="f"
          class="ph-hover-host"
          :class="{ 'fs-active': f === active }"
          @click="open = false; $emit('open', f)"
          :title="f"
        >
          <span class="fs-name">{{ f }}</span>
          <span v-if="showActions" class="fs-item-actions ph-hover-actions" @click.stop>
            <button class="fs-act" title="Rename" @click="$emit('rename', f)">✎</button>
            <button class="fs-act fs-act-danger" title="Delete" @click="$emit('delete', f)">✕</button>
          </span>
        </li>
        <li v-if="!filteredFiles.length" class="fs-empty">No files</li>
      </ul>
    </aside>
  </div>
</template>

<script setup>
import { ref, computed } from 'vue'

const props = defineProps({
  title: { type: String, default: 'Files' },
  files: { type: Array, default: () => [] },
  active: { type: String, default: null },
  showCreate: { type: Boolean, default: false },
  showActions: { type: Boolean, default: true }
})

defineEmits(['open', 'create', 'rename', 'delete'])

const open = ref(false)
const filterText = ref('')

const filteredFiles = computed(() => {
  const q = filterText.value.trim().toLowerCase()
  return q ? props.files.filter(f => String(f).toLowerCase().includes(q)) : props.files
})
</script>

<style scoped>
.fs-root { display: inline-flex; align-items: center; }

.fs-trigger {
  border: 1px solid rgba(255, 255, 255, 0.16);
  background: transparent;
  color: #e2e8f0;
  font-size: 16px;
  line-height: 1;
  width: 28px;
  height: 28px;
  border-radius: 5px;
  cursor: pointer;
}
.fs-trigger:hover { background: rgba(255, 255, 255, 0.12); color: #fff; }

.fs-backdrop {
  position: fixed;
  inset: 0;
  background: rgba(15, 23, 42, 0.35);
  z-index: 1050;
}

.fs-drawer {
  position: fixed;
  top: 0;
  left: 0;
  bottom: 0;
  width: 280px;
  max-width: 85vw;
  background: var(--ph-surface);
  border-right: 1px solid var(--ph-border);
  box-shadow: 4px 0 20px rgba(15, 23, 42, 0.15);
  z-index: 1060;
  display: flex;
  flex-direction: column;
}

.fs-header {
  display: flex;
  align-items: center;
  justify-content: space-between;
  padding: 11px 14px;
  background: #18212f;
  color: #fff;
}
.fs-title { font-weight: 600; font-size: 13px; letter-spacing: 0.03em; text-transform: uppercase; }
.fs-close { display: inline-flex; align-items: center; justify-content: center; border: none; background: transparent; color: #cbd5e1; font-size: 15px; cursor: pointer; padding: 4px; border-radius: 4px; }
.fs-close:hover { background: rgba(255, 255, 255, 0.14); color: #fff; }

.fs-controls {
  display: flex;
  gap: 6px;
  padding: 9px 10px;
  border-bottom: 1px solid var(--ph-border);
  background: var(--ph-surface-2);
}
.fs-search { flex: 1; padding: 4px 8px; font-size: 12.5px; font-family: var(--ph-font-sans); }

.fs-list {
  list-style: none;
  margin: 0;
  padding: 6px;
  flex: 1;
  overflow-y: auto;
}
.fs-list li {
  display: flex;
  align-items: center;
  gap: 6px;
  padding: 5px 8px;
  border-radius: 5px;
  cursor: pointer;
  font-family: var(--ph-font-mono);
  font-size: 12.5px;
  color: var(--ph-ink);
}
.fs-list li:hover { background: var(--ph-surface-3); }
.fs-list li.fs-active { background: var(--ph-accent-soft); color: var(--ph-accent); font-weight: 600; }
.fs-name { flex: 1; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }

.fs-item-actions { display: inline-flex; gap: 2px; flex-shrink: 0; }
.fs-act { border: none; background: transparent; color: var(--ph-ink-muted); font-size: 12px; padding: 1px 5px; cursor: pointer; border-radius: 3px; }
.fs-act:hover { background: #e2e8f0; color: var(--ph-ink); }
.fs-act-danger:hover { background: var(--ph-err-bg); color: var(--ph-err); }
.fs-empty { color: var(--ph-ink-subtle); font-style: italic; cursor: default !important; font-family: var(--ph-font-sans) !important; }
.fs-empty:hover { background: transparent !important; }
</style>
