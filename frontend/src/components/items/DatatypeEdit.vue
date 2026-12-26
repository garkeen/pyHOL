<template>
  <form>
    <div v-for="(grp, gi) in local.groups" :key="gi" class="dt-group">
      <div class="dt-head">
        <label class="keyword">{{ gi === 0 ? 'datatype' : 'and' }}</label>
        <input class="form-control form-control-sm d-inline-block" style="width:150px"
               v-model="grp.name" placeholder="type name"/>
        <label class="keyword ms-2">args</label>
        <input class="form-control form-control-sm d-inline-block" style="width:130px"
               v-model="grp.args_str" placeholder="'a 'b"/>
        <span class="form-element">=</span>
        <button v-if="local.groups.length > 1" type="button"
                class="btn btn-sm btn-outline-danger ms-auto"
                @click="remove_group(gi)" title="Remove member">✕</button>
      </div>
      <div class="mt-2">
        <ExpressionEdit v-model="grp.constrs" min-width="320"/>
      </div>
    </div>

    <div class="hint">
      One constructor per line: <code>C</code> or <code>C (arg1 :: T1) (arg2 :: T2)</code>
      (optional trailing <code>:: ret_type</code> is accepted).
    </div>

    <div class="mt-2">
      <button type="button" class="btn btn-sm btn-outline-primary" @click="add_group">+ Add mutual datatype (and)</button>
    </div>

    <pre class="ext-output" v-if="ext">{{ formatExt(ext) }}</pre>
  </form>
</template>

<script setup>
import { reactive } from 'vue'
import ExpressionEdit from '../util/ExpressionEdit.vue'

const props = defineProps({
  item: { type: Object, required: true },
  old_item: { type: Object, default: null },
  ext: { type: [String, Array], default: '' }
})

const source = props.item || props.old_item

const toStr = (v) => {
  if (typeof v === 'string') return v
  if (Array.isArray(v)) return v.map(item => (item && item.text) ? item.text : String(item)).join('\n')
  if (v == null) return ''
  return String(v)
}

const splitFunType = (ty) => {
  const parts = []
  let cur = ''
  let depth = 0
  for (let i = 0; i < ty.length; i++) {
    const ch = ty[i]
    if (ch === '(') { depth++; cur += ch }
    else if (ch === ')') { depth--; cur += ch }
    else if (ch === '⇒' && depth === 0) {
      if (cur.trim()) parts.push(cur.trim())
      cur = ''
    } else if (ch === '=' && ty[i + 1] === '>' && depth === 0) {
      if (cur.trim()) parts.push(cur.trim())
      cur = ''
      i++
    } else {
      cur += ch
    }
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
      const parts = [con.name]
      for (let i = 0; i < args.length; i++) {
        parts.push(i < argTypes.length ? `(${args[i]} :: ${argTypes[i]})` : `(${args[i]})`)
      }
      return parts.join(' ')
    }).join('\n')
  }
  return ''
}

const parseArgs = (s) => String(s || '')
  .replace(/,/g, ' ')
  .split(/\s+/)
  .map(a => a.replace(/^'+/, '').trim())
  .filter(Boolean)

const makeGroup = (g, editGroup) => {
  const rawName = toStr(g.name)
  const argsList = Array.isArray(g.args) ? g.args : []
  return {
    name: rawName,
    args_str: argsList.map(a => "'" + String(a).replace(/^'+/, '')).join(' '),
    constrs: constrsToString(g.constrs, editGroup && editGroup.constrs)
  }
}

const editObj = source.edit || {}
const initialGroups = Array.isArray(source.groups) && source.groups.length > 0
  ? source.groups.map((g, i) => makeGroup(g, Array.isArray(editObj.groups) ? editObj.groups[i] : null))
  : [makeGroup(source, editObj)]

const local = reactive({
  groups: initialGroups
})

const add_group = () => {
  local.groups.push({ name: '', args_str: '', constrs: '' })
}

const remove_group = (idx) => {
  if (local.groups.length > 1) local.groups.splice(idx, 1)
}

const formatExt = (v) => Array.isArray(v) ? v.join('\n') : String(v)

defineExpose({
  getData: () => {
    if (local.groups.length === 1) {
      const g = local.groups[0]
      return {
        ty: 'type.ind',
        name: g.name.trim(),
        args: parseArgs(g.args_str),
        constrs: g.constrs
      }
    }
    return {
      ty: 'type.ind',
      name: local.groups.map(g => g.name.trim()).filter(Boolean).join(' and '),
      groups: local.groups.map(g => ({
        name: g.name.trim(),
        args: parseArgs(g.args_str),
        constrs: g.constrs
      }))
    }
  }
})
</script>

<style scoped>
.dt-group { border: 1px solid #e0e0e0; border-radius: 4px; padding: 8px; margin-bottom: 8px; background: #fff; }
.dt-head { display: flex; align-items: center; gap: 4px; flex-wrap: wrap; }
.keyword { font-weight: bold; color: #006000; margin-right: 4px; }
.form-element { margin: 0 3px; font-family: Consolas, monospace; }
.hint { font-size: 11px; color: #888; margin-top: 4px; }
code { font-family: Consolas, monospace; }
.ext-output { margin-top: 5px; padding: 5px; background: #f5f5f5; border: 1px solid #ddd; font-size: 12px; font-family: Consolas, monospace; max-height: 220px; overflow-y: auto; }
</style>
