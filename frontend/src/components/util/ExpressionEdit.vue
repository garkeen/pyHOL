<template>
  <div class="expr-wrap" :class="{ 'expr-block': block || !singleLine }">
    <pre class="test-width" ref="test_width"></pre>
    <div class="expr-shell">
      <input
        v-if="singleLine"
        ref="input"
        spellcheck="false"
        class="ph-input expr-input"
        :style="singleLineStyle"
        :value="displayValue"
        :placeholder="placeholder"
        @input="handle_input"
        @keydown="replace_unicode"
      />
      <textarea
        v-else
        ref="input"
        spellcheck="false"
        class="ph-input expr-textarea"
        :value="displayValue"
        :placeholder="placeholder"
        :rows="rows"
        @input="handle_input"
        @keydown="replace_unicode"
      />
      <button
        v-if="showSymBtn"
        type="button"
        class="expr-sym-btn"
        :class="{ active: paletteOpen }"
        title="HOL symbols (or press Tab after \forall, \lambda, -->)"
        @click.prevent="paletteOpen = !paletteOpen"
      >∀ λ</button>
    </div>

    <div v-if="paletteOpen && showSymBtn" class="expr-sym-bar">
      <button
        v-for="[sym, desc] in SYMBOLS"
        :key="sym"
        type="button"
        class="expr-sym-chip"
        :title="desc"
        @mousedown.prevent="insertSymbol(sym)"
      >{{ sym }}</button>
    </div>
  </div>
</template>

<script setup>
import { ref, computed, watch, nextTick, onMounted } from 'vue'

const props = defineProps({
  minWidth: { default: '220', type: [String, Number] },
  singleLine: { default: false, type: Boolean },
  block: { default: false, type: Boolean },
  symbols: { default: true, type: Boolean },
  modelValue: { default: '', type: [String, Array] },
  placeholder: { default: '', type: String }
})

const emit = defineEmits(['update:modelValue'])
const input = ref(null)
const test_width = ref(null)
const paletteOpen = ref(false)
const measuredWidth = ref(null)

const showSymBtn = computed(() => props.symbols && (!props.singleLine || props.block))

const SYMBOLS = [
  ['∀', '\\forall or ! + Tab'], ['∃', '\\exists or ? + Tab'], ['λ', '\\lambda or % + Tab'],
  ['⇒', '=> + Tab'], ['⟶', '--> + Tab'], ['⟷', '<--> + Tab'],
  ['∧', '\\and or & + Tab'], ['∨', '\\or or | + Tab'], ['¬', '\\not or ~ + Tab'],
  ['∈', '\\in + Tab'], ['⊆', '\\subset + Tab'], ['∪', '\\union + Tab'],
  ['∩', '\\inter + Tab'], ['∅', '\\empty + Tab'], ['≤', '<= + Tab'],
  ['≥', '>= + Tab'], ['∘', '\\circ + Tab'],
]

const REPLACEMENTS = [
  ['\\lambda', 'λ'], ['%', 'λ'], ['\\forall', '∀'], ['!', '∀'],
  ['\\exists', '∃'], ['?', '∃'], ['\\and', '∧'], ['&', '∧'],
  ['\\or', '∨'], ['|', '∨'], ['<-->', '⟷'], ['-->', '⟶'],
  ['~', '¬'], ['\\not', '¬'], ['=>', '⇒'], ['\\empty', '∅'],
  ['\\Inter', '⋂'], ['\\inter', '∩'], ['\\Union', '⋃'], ['\\union', '∪'],
  ['\\circ', '∘'], ['\\in', '∈'], ['\\subset', '⊆'], ['<=', '≤'], ['>=', '≥'],
]

const displayValue = computed(() => {
  if (Array.isArray(props.modelValue)) {
    return props.modelValue.map(v => (v && typeof v === 'object' && v.text ? v.text : String(v))).join('\n')
  }
  return props.modelValue || ''
})

const rows = computed(() => Math.max(2, displayValue.value.split('\n').length))

const singleLineStyle = computed(() => {
  if (props.block) return { width: '100%' }
  const min = Number(props.minWidth) || 120
  return { width: `${Math.max(min, measuredWidth.value || min)}px`, maxWidth: '100%' }
})

const adjustSize = () => {
  if (!input.value) return
  if (props.singleLine) {
    if (props.block || !test_width.value) return
    test_width.value.textContent = input.value.value || props.placeholder || ''
    test_width.value.style.display = 'inline-block'
    measuredWidth.value = test_width.value.offsetWidth + 24
    test_width.value.style.display = 'none'
  } else {
    input.value.rows = Math.max(2, (input.value.value || '').split('\n').length)
  }
}

const handle_input = (e) => {
  emit('update:modelValue', e.target.value)
  nextTick(adjustSize)
}

const replace_unicode = (e) => {
  if (!input.value || e.key !== 'Tab') return
  const content = input.value.value
  const pos = input.value.selectionStart
  if (!pos) return
  for (const [src, repl] of REPLACEMENTS) {
    if (pos >= src.length && content.substring(pos - src.length, pos) === src) {
      e.preventDefault()
      const next = content.slice(0, pos - src.length) + repl + content.slice(pos)
      const caret = pos - src.length + repl.length
      emit('update:modelValue', next)
      nextTick(() => {
        if (input.value) {
          input.value.value = next
          input.value.setSelectionRange(caret, caret)
          adjustSize()
        }
      })
      return
    }
  }
}

const insertSymbol = (sym) => {
  if (!input.value) return
  const el = input.value
  const content = el.value || ''
  const start = el.selectionStart ?? content.length
  const end = el.selectionEnd ?? start
  const next = content.slice(0, start) + sym + content.slice(end)
  const caret = start + sym.length
  emit('update:modelValue', next)
  nextTick(() => {
    if (input.value) {
      input.value.focus()
      input.value.value = next
      input.value.setSelectionRange(caret, caret)
      adjustSize()
    }
  })
}

watch(() => props.modelValue, () => nextTick(adjustSize))
onMounted(adjustSize)
</script>

<style scoped>
.expr-wrap { display: inline-flex; flex-direction: column; max-width: 100%; vertical-align: middle; }
.expr-block { display: flex; width: 100%; }
.expr-shell { position: relative; display: flex; align-items: stretch; max-width: 100%; }
.expr-textarea { width: 100%; min-height: 54px; resize: vertical; padding: 6px 42px 6px 9px; line-height: 1.5; }
.expr-sym-btn {
  position: absolute;
  top: 4px;
  right: 5px;
  border: 1px solid var(--ph-border);
  background: var(--ph-surface-2);
  color: var(--ph-ink-muted);
  font-family: var(--ph-font-mono);
  font-size: 11px;
  padding: 1px 5px;
  border-radius: 4px;
  cursor: pointer;
}
.expr-sym-btn:hover, .expr-sym-btn.active { background: var(--ph-accent-soft); border-color: var(--ph-accent); color: var(--ph-accent); }
.expr-sym-bar {
  display: flex;
  flex-wrap: wrap;
  gap: 3px;
  margin-top: 4px;
  padding: 5px 6px;
  background: var(--ph-surface-2);
  border: 1px solid var(--ph-border);
  border-radius: 5px;
}
.expr-sym-chip {
  min-width: 24px;
  height: 22px;
  padding: 0 5px;
  border: 1px solid var(--ph-border-strong);
  background: var(--ph-surface);
  color: var(--ph-ink);
  font-family: var(--ph-font-mono);
  font-size: 12.5px;
  border-radius: 4px;
  cursor: pointer;
}
.expr-sym-chip:hover { background: var(--ph-accent-soft); border-color: var(--ph-accent); color: var(--ph-accent); }
.test-width { display: none; padding: 5px 9px; font-family: var(--ph-font-mono); font-size: 13px; white-space: pre; }
</style>
