<template>
  <div class="ph-history">
    <div class="ph-history-head">
      <span class="ph-history-title">History</span>
      <div class="ph-history-nav">
        <button class="ph-btn ph-btn-xs ph-btn-icon" @click="$emit('goto-step', historyIdx - 1)" :disabled="historyIdx <= 0">←</button>
        <span class="ph-history-idx">{{ historyIdx }}/{{ history.length }}</span>
        <button class="ph-btn ph-btn-xs ph-btn-icon" @click="$emit('goto-step', historyIdx + 1)" :disabled="historyIdx >= history.length">→</button>
      </div>
    </div>

    <div v-if="openGoals.length > 0" class="ph-goals-box">
      <div class="ph-goals-title">Open Goals ({{ openGoals.length }})</div>
      <div v-for="(g, i) in openGoals" :key="i" class="ph-goal-row">
        <span class="ph-goal-sid">#{{ typeof g === 'object' ? g.sid : g }}</span>
        <span v-if="typeof g === 'object' && g.prop" class="ph-goal-prop">{{ g.prop }}</span>
      </div>
    </div>

    <div class="ph-history-list">
      <div class="ph-history-item" :class="{ selected: historyIdx === 0 }" @click="$emit('goto-step', 0)">
        <span class="ph-step-num">0</span>
        <span class="ph-step-text">Initial</span>
      </div>
      <div
        v-for="(h, i) in history"
        :key="i"
        class="ph-history-item"
        :class="{ selected: historyIdx === i + 1 }"
        @click="$emit('goto-step', i + 1)"
      >
        <span class="ph-step-num">{{ i + 1 }}</span>
        <span v-if="formatHistory(h)" class="ph-step-text">{{ formatHistory(h) }}</span>
      </div>
    </div>
  </div>
</template>

<script setup>
defineProps({
  history: { type: Array, default: () => [] },
  historyIdx: { type: Number, default: 0 },
  openGoals: { type: Array, default: () => [] }
})

defineEmits(['goto-step'])

const formatHistory = (h) => {
  if (!h) return ''
  if (h.display) {
    let s = h.display
    if (h.facts && h.facts.length) s += ' from #' + h.facts.join(' #')
    if (h.goal !== undefined && h.goal !== null && h.goal !== 0) s += ' goal=' + h.goal
    return s
  }
  if (h.step_output) {
    return Array.isArray(h.step_output) ? h.step_output.map(x => x.text || String(x)).join('') : String(h.step_output)
  }
  let s = h.method_name || ''
  if (h.goal !== undefined && h.goal !== null) s += ' goal=' + h.goal
  if (h.facts && h.facts.length) s += ' facts=[' + h.facts.join(',') + ']'
  return s
}
</script>

<style scoped>
.ph-history { display: flex; flex-direction: column; height: 100%; overflow: hidden; background: var(--ph-surface-2); }
.ph-history-head { display: flex; align-items: center; justify-content: space-between; padding: 7px 8px; gap: 4px; border-bottom: 1px solid var(--ph-border); background: var(--ph-surface); }
.ph-history-title { font-weight: 600; font-size: 12px; color: var(--ph-ink-2); }
.ph-history-nav { display: flex; align-items: center; gap: 2px; flex-shrink: 0; }
.ph-history-idx { font-family: var(--ph-font-mono); font-size: 11px; color: var(--ph-ink-muted); min-width: 28px; text-align: center; }
.ph-goals-box { padding: 6px 8px; border-bottom: 1px solid var(--ph-border); max-height: 36%; overflow-y: auto; }
.ph-goals-title { font-size: 11px; font-weight: 600; color: var(--ph-err); margin-bottom: 3px; }
.ph-goal-row { font-family: var(--ph-font-mono); font-size: 11.5px; color: var(--ph-ink-2); padding: 2px 4px; word-break: break-word; }
.ph-goal-sid { color: var(--ph-err); font-weight: 600; margin-right: 4px; }
.ph-history-list { flex: 1; overflow-y: auto; padding: 4px; }
.ph-history-item { display: flex; gap: 6px; padding: 4px 6px; border-radius: 4px; cursor: pointer; font-size: 12px; }
.ph-history-item:hover { background: var(--ph-surface-3); }
.ph-history-item.selected { background: var(--ph-accent-soft); color: var(--ph-accent); font-weight: 600; }
.ph-step-num { font-family: var(--ph-font-mono); font-size: 11px; color: var(--ph-ink-subtle); min-width: 18px; text-align: right; flex-shrink: 0; }
.ph-step-text { font-family: var(--ph-font-mono); font-size: 11.5px; word-break: break-word; }
</style>
