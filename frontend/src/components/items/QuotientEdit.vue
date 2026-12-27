<template>
  <form class="ph-edit-form" @submit.prevent>
    <div class="ph-edit-grid-3">
      <div class="ph-field">
        <label class="ph-field-label"><span class="ph-kw-tag">quotient</span> Name</label>
        <input class="ph-input" v-model="local.name" placeholder="new type name" spellcheck="false" />
      </div>
      <div class="ph-field">
        <label class="ph-field-label"><code>abs</code></label>
        <input class="ph-input" v-model="local.abs" placeholder="abs" spellcheck="false" />
      </div>
      <div class="ph-field">
        <label class="ph-field-label"><code>rep</code></label>
        <input class="ph-input" v-model="local.rep" placeholder="rep" spellcheck="false" />
      </div>
    </div>

    <div class="ph-field">
      <label class="ph-field-label"><span class="ph-kw-tag">relation</span> Equivalence Relation</label>
      <ExpressionEdit v-model="local.rel" block single-line />
    </div>

    <div class="ph-field">
      <label class="ph-field-label"><span class="ph-kw-tag">domain</span> Optional Partial Predicate</label>
      <ExpressionEdit v-model="local.domain" block single-line />
    </div>

    <div class="ph-hint-box">
      Relation must have type <code>A ⇒ A ⇒ bool</code>; annotate when needed, e.g. <code>(equals :: 'a ⇒ 'a ⇒ bool)</code>.
      <span v-if="props.item.type"> Type: <code>{{ props.item.type }}</code></span>
    </div>

    <ExtPreview :ext="ext" />
  </form>
</template>

<script setup>
import { reactive } from 'vue'
import { toStr } from '../../utils/itemEdit'
import ExpressionEdit from '../util/ExpressionEdit.vue'
import ExtPreview from './ExtPreview.vue'

const props = defineProps({
  item: { type: Object, required: true },
  ext: { type: [String, Array], default: '' }
})

const local = reactive({
  name: toStr(props.item.name),
  abs: toStr(props.item.abs),
  rep: toStr(props.item.rep),
  rel: toStr(props.item.rel),
  domain: toStr(props.item.domain)
})

defineExpose({
  getData: () => {
    const out = { ty: 'type.quot', name: local.name, abs: local.abs, rep: local.rep, rel: local.rel }
    if (local.domain && local.domain.trim()) out.domain = local.domain.trim()
    return out
  }
})
</script>
