<template>
  <form class="ph-edit-form" @submit.prevent>
    <div v-for="(grp, gi) in local.groups" :key="gi" class="ph-group-card">
      <div class="ph-group-header">
        <span class="ph-kw-tag">{{ gi === 0 ? 'datatype' : 'and' }}</span>
        <button v-if="local.groups.length > 1" type="button" class="ph-btn ph-btn-xs ph-btn-danger-ghost" @click="remove_group(gi)">
          Remove
        </button>
      </div>

      <div class="ph-edit-grid">
        <div class="ph-field">
          <label class="ph-field-label">Type Name</label>
          <input class="ph-input" v-model="grp.name" placeholder="type name" spellcheck="false" />
        </div>
        <div class="ph-field">
          <label class="ph-field-label"><span class="ph-kw-tag">args</span> Parameters</label>
          <input class="ph-input" v-model="grp.args_str" placeholder="'a 'b" spellcheck="false" />
        </div>
      </div>

      <div class="ph-field">
        <label class="ph-field-label"><span class="ph-kw-tag">=</span> Constructors</label>
        <ExpressionEdit v-model="grp.constrs" block placeholder="Nil&#10;Cons (hd :: 'a) (tl :: 'a list)" />
      </div>
    </div>

    <div>
      <button type="button" class="ph-btn ph-btn-sm" @click="add_group">+ Add mutual datatype (and)</button>
    </div>

    <div class="ph-hint-box">
      One constructor per line: <code>C</code> or <code>C (arg1 :: T1) (arg2 :: T2)</code> (optional trailing <code>:: ret_type</code>).
    </div>
    <ExtPreview :ext="ext" />
  </form>
</template>

<script setup>
import { reactive } from 'vue'
import { toStr, formatArgs, parseArgs } from '../../utils/itemEdit'
import ExpressionEdit from '../util/ExpressionEdit.vue'
import ExtPreview from './ExtPreview.vue'

const props = defineProps({
  item: { type: Object, required: true },
  old_item: { type: Object, default: null },
  ext: { type: [String, Array], default: '' }
})

const source = props.item || props.old_item

const splitFunType = (ty) => {
  const parts = []
  let cur = '', depth = 0
  for (let i = 0; i < ty.length; i++) {
    const ch = ty[i]
    if (ch === '(') { depth++; cur += ch }
    else if (ch === ')') { depth--; cur += ch }
    else if (ch === '⇒' && depth === 0) { if (cur.trim()) parts.push(cur.trim()); cur = '' }
    else if (ch === '=' && ty[i + 1] === '>' && depth === 0) { if (cur.trim()) parts.push(cur.trim()); cur = ''; i++ }
    else cur += ch
  }
  if (cur.trim()) parts.push(cur.trim())
  return parts.length > 1 ? parts.slice(0, -1) : []
}

const constrsToString = (c, editConstrs) => {
  if (typeof editConstrs === 'string' && editConstrs.trim()) return editConstrs
  if (typeof c === 'string') return c
  if (Array.isArray(c)) {
    return c.map(con => {
      if (typeof con === 'string') return con
      const args = con.args || []
      if (!args.length) return con.name
      const argTypes = splitFunType(con.type || '')
      return [con.name, ...args.map((a, i) => i < argTypes.length ? `(${a} :: ${argTypes[i]})` : `(${a})`)].join(' ')
    }).join('\n')
  }
  return ''
}

const makeGroup = (g, editGroup) => ({
  name: toStr(g.name),
  args_str: formatArgs(g.args),
  constrs: constrsToString(g.constrs, editGroup && editGroup.constrs)
})

const editObj = source.edit || {}
const local = reactive({
  groups: Array.isArray(source.groups) && source.groups.length > 0
    ? source.groups.map((g, i) => makeGroup(g, Array.isArray(editObj.groups) ? editObj.groups[i] : null))
    : [makeGroup(source, editObj)]
})

const add_group = () => local.groups.push({ name: '', args_str: '', constrs: '' })
const remove_group = (idx) => { if (local.groups.length > 1) local.groups.splice(idx, 1) }

defineExpose({
  getData: () => {
    if (local.groups.length === 1) {
      const g = local.groups[0]
      return { ty: 'type.ind', name: g.name.trim(), args: parseArgs(g.args_str), constrs: g.constrs }
    }
    return {
      ty: 'type.ind',
      name: local.groups.map(g => g.name.trim()).filter(Boolean).join(' and '),
      groups: local.groups.map(g => ({ name: g.name.trim(), args: parseArgs(g.args_str), constrs: g.constrs }))
    }
  }
})
</script>
