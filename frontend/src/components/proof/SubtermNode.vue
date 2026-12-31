<template>
  <span
    class="st-node"
    :class="{
      'st-hover': hoverLoc === node.loc && selectedLoc !== node.loc,
      'st-selected': selectedLoc === node.loc,
      'st-truncated': Boolean(node.truncated),
    }"
    :title="'loc=' + (node.loc || '(root)')"
    @mouseover.stop="$emit('hover', node.loc)"
    @mouseout.stop="$emit('hover', null)"
    @click.stop="onNodeClick"
  >
    <template v-if="isCollapsed">
      <button
        type="button"
        class="st-expand-pill"
        :title="'Expand subtree at loc=' + (node.loc || '(root)')"
        @click.stop="$emit('expand', node.loc)"
      >⟨…⟩</button>
    </template>
    <template v-else-if="node.parts && node.parts.length">
      <template v-for="(part, i) in node.parts" :key="i">
        <span
          v-if="part.raw !== undefined"
          :class="{ 'st-hit': part.hit }"
          @mouseover.stop="part.hit ? $emit('hover', node.loc) : null"
          @click.stop="part.hit ? $emit('select', node.loc) : null"
        >{{ part.raw }}</span>
        <SubtermNode
          v-else
          :node="part"
          :depth="depth + 1"
          :selected-loc="selectedLoc"
          :hover-loc="hoverLoc"
          :collapse-depth="collapseDepth"
          :expanded-locs="expandedLocs"
          @hover="$emit('hover', $event)"
          @select="$emit('select', $event)"
          @expand="$emit('expand', $event)"
        />
      </template>
    </template>
    <template v-else>{{ node.text }}</template>
  </span>
</template>

<script setup>
import { computed } from 'vue'

defineOptions({ name: 'SubtermNode' })

const props = defineProps({
  node: { type: Object, required: true },
  depth: { type: Number, default: 0 },
  selectedLoc: { type: String, default: '' },
  hoverLoc: { type: String, default: null },
  collapseDepth: { type: Number, default: 99 },
  expandedLocs: { type: Object, required: true },
})

const emit = defineEmits(['hover', 'select', 'expand'])

const isCollapsed = computed(() =>
  Boolean(props.node.parts && props.node.parts.length) &&
  props.depth >= props.collapseDepth &&
  !props.expandedLocs.has(props.node.loc)
)

const onNodeClick = () => {
  if (isCollapsed.value) emit('expand', props.node.loc)
  else emit('select', props.node.loc)
}
</script>

<style scoped>
.st-node {
  border-radius: 3px;
  padding: 0 1px;
  border: 1px solid transparent;
  cursor: pointer;
}
.st-hover {
  background: rgba(59, 91, 219, 0.12);
  border-color: rgba(59, 91, 219, 0.45);
}
.st-selected {
  background: rgba(59, 91, 219, 0.22);
  border-color: var(--ph-accent);
  font-weight: 600;
}
.st-truncated {
  border-style: dashed;
  border-color: var(--ph-warn);
}
.st-hit { cursor: pointer; }
.st-expand-pill {
  font-family: var(--ph-font-mono);
  font-size: 11px;
  line-height: 1.2;
  padding: 0 4px;
  border-radius: 3px;
  border: 1px dashed var(--ph-border-strong);
  background: var(--ph-surface);
  color: var(--ph-ink-muted);
  cursor: pointer;
}
.st-expand-pill:hover { border-color: var(--ph-accent); color: var(--ph-accent); }
</style>
