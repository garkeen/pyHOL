<template>
  <div
    v-if="line !== undefined && line.rule !== 'intros'"
    class="pline"
    :class="{ 'pline-hover': hover && (can_select || line.is_goal) }"
    @mouseenter="hover = can_select || line.is_goal"
    @mouseleave="hover = false"
  >
    <span class="pline-num">#{{ line.id || line.sid }}</span>
    <span class="item-text" v-html="indent" />

    <span v-if="line.rule === 'assume'">
      <span class="item-text keyword2">assume </span>
      <span class="sid-inline">[{{ line.sid }}]</span>
      <span
        :class="{ 'fact-clickable': can_select, 'fact-selected': is_fact }"
        @click.stop="onPropClick"
      >
        <Expression v-if="propDisplay" :line="propDisplay" />
      </span>
    </span>

    <span v-else-if="line.rule === 'variable'">
      <span class="item-text keyword2">fix </span>
      <span class="sid-inline">[{{ line.sid }}]</span>
      <Expression v-if="varDisplay" :line="varDisplay" />
    </span>

    <span v-else-if="line.rule === 'subproof'">
      <span v-if="line.case" class="item-text keyword3">case {{ line.case }}: </span>
      <span class="item-text keyword1">have </span>
      <span class="sid-inline">[{{ line.sid }}]</span>
      <span
        :class="{ 'fact-clickable': can_select, 'fact-selected': is_fact }"
        @click.stop="onPropClick"
      >
        <Expression v-if="propDisplay" :line="propDisplay" />
      </span>
      <span class="item-text keyword1"> with</span>
    </span>

    <span v-else-if="line.rule === 'obtain'">
      <span class="item-text keyword2">obtain </span>
      <span class="sid-inline">[{{ line.sid }}]</span>
      <span class="item-text">{{ line.args }}</span>
      <span v-if="line.prevs && line.prevs.length > 0">
        <span class="item-text keyword3"> from </span>
        <span class="item-text">[{{ line.prevs.join(', ') }}]</span>
      </span>
    </span>

    <span v-else>
      <span v-if="line.case" class="item-text keyword3">case {{ line.case }}: </span>
      <span v-if="line.origin === 'cut'" class="item-text keyword2">cut </span>
      <span v-else-if="line.goal_pos !== false" class="item-text keyword2">show </span>
      <span v-else class="item-text keyword1">have </span>
      <span class="sid-inline">[{{ line.sid }}]</span>
      <span
        :class="line.is_goal
          ? { 'goal-prop-clickable': true, 'goal-prop-selected': is_goal }
          : { 'fact-clickable': can_select, 'fact-selected': is_fact }"
        :title="line.is_goal ? 'Click to select as goal' : (can_select ? 'Click to toggle as fact' : '')"
        @click.stop="onPropClick"
      >
        <Expression v-if="propDisplay" :line="propDisplay" />
      </span>
      <span class="item-text keyword3"> by </span>
      <span
        v-if="line.rule === 'sorry'"
        class="sorry-clickable"
        :class="{ 'sorry-goal': is_goal }"
        title="Click to select as goal"
        @click.stop="$emit('select-goal')"
      >{{ line.origin === 'cut' ? 'cut' : 'sorry' }}</span>
      <span v-else-if="!APPLY_THEOREM_RULES.includes(line.rule)" class="item-text rule-label">{{ line.rule }}</span>
      <span v-if="argDisplay"><Expression :line="argDisplay" /></span>
      <span v-if="line.prevs && line.prevs.length > 0">
        <span class="item-text keyword3"> from </span>
        <span class="item-text">[{{ line.prevs.join(', ') }}]</span>
      </span>
    </span>
  </div>
</template>

<script setup>
import { ref, computed } from 'vue'
import Expression from '../util/Expression.vue'

const props = defineProps({
  line: { type: Object, required: true },
  is_goal: { type: Boolean, default: false },
  is_fact: { type: Boolean, default: false },
  can_select: { type: Boolean, default: false }
})

const emit = defineEmits(['select-fact', 'select-goal'])
const hover = ref(false)
const APPLY_THEOREM_RULES = ['apply_theorem', 'apply_theorem_for', 'apply_theorem_inst', 'rewrite_fact', 'rewrite_fact_sym', 'resolve_theorem']

// Clicking an open goal's proposition selects it as a goal (open goals are never facts).
const onPropClick = () => {
  if (props.line.is_goal) emit('select-goal')
  else if (props.can_select) emit('select-fact')
}

const indent = computed(() => {
  const depth = props.line?.indent
  return depth ? '&nbsp;&nbsp;'.repeat(depth) : ''
})

const propDisplay = computed(() => props.line ? (props.line.th_hl || props.line.th || '') : '')
const argDisplay = computed(() => {
  const line = props.line
  if (!line) return ''
  if (line.args_hl) return line.args_hl
  if (line.args == null) return ''
  return Array.isArray(line.args) ? line.args.join(', ') : String(line.args)
})
const varDisplay = computed(() => {
  const line = props.line
  if (!line) return ''
  if (Array.isArray(line.args) && line.args.length === 2) return `${line.args[0]} :: ${line.args[1]}`
  return argDisplay.value
})
</script>

<style scoped>
.pline { font-size: 13.5px; line-height: 1.55; white-space: nowrap; }
.pline-hover { background: var(--ph-surface-2); }
.pline-num { display: inline-block; width: 44px; font-size: 11px; color: var(--ph-ink-subtle); }
.sid-inline { color: var(--ph-ink-subtle); font-size: 10.5px; margin-right: 3px; }
.fact-clickable { cursor: pointer; border-radius: 3px; padding: 0 3px; }
.fact-clickable:hover { background: var(--ph-accent-soft); }
.fact-selected { background: #fde68a; font-weight: 600; }
.goal-prop-clickable { cursor: pointer; border-radius: 3px; padding: 0 3px; }
.goal-prop-clickable:hover { background: var(--ph-err-bg); }
.goal-prop-selected { background: #fee2e2; font-weight: 600; }
.sorry-clickable { cursor: pointer; padding: 0 5px; border-radius: 3px; font-weight: 700; color: var(--ph-err); }
.sorry-clickable:hover { background: var(--ph-err-bg); }
.sorry-goal { background: var(--ph-err); color: #fff; }
.rule-label { margin-right: 0.45em; }
.keyword1 { color: var(--ph-accent); font-weight: 700; }
.keyword2 { color: var(--ph-kw); font-weight: 700; }
.keyword3 { color: var(--ph-ink); font-weight: 700; }
</style>
