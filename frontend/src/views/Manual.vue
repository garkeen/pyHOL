<template>
  <div class="manual-container">
    <AppNavbar>
      <template #left>
        <FileSidebar title="Manual" :files="file_names" :active="current" :show-actions="false" @open="load_file" />
      </template>
      <template #right>
        <span v-if="current" class="nav-doc-label">{{ current }}.md</span>
      </template>
    </AppNavbar>

    <div class="manual-body">
      <div v-if="notice" class="manual-notice">
        <span>{{ notice }}</span>
        <button type="button" class="ph-btn ph-btn-xs ph-btn-ghost" @click="notice = ''">✕</button>
      </div>
      <div v-if="loading" class="loading-state"><div class="ph-spinner"></div><p>Loading...</p></div>
      <article v-else-if="html" class="manual-paper">
        <div class="manual-content" @click="on_click" v-html="html"></div>
      </article>
      <div v-else class="empty-state"><p>Select a file</p></div>
    </div>
  </div>
</template>

<script setup>
import { ref, computed, onMounted } from 'vue'
import api from '../api/index'
import AppNavbar from '../components/AppNavbar.vue'
import FileSidebar from '../components/FileSidebar.vue'

const files = ref([])
const current = ref('')
const html = ref('')
const loading = ref(false)
const notice = ref('')

const file_names = computed(() => files.value.map(f => f.name))

const load_file = async (name) => {
  current.value = name
  notice.value = ''
  loading.value = true
  try {
    const res = await api.post('/manual-load', { name })
    html.value = res.data.ok
      ? render_markdown(res.data.text)
      : `<div class="alert alert-danger">${escape_html(res.data.error || '')}</div>`
  } catch (e) {
    html.value = '<div class="alert alert-danger">Failed to load manual</div>'
  } finally {
    loading.value = false
  }
}

const on_click = (e) => {
  const a = e.target.closest('a')
  if (!a) return
  const href = a.getAttribute('href') || ''
  const pathPart = href.split('#')[0]
  if (pathPart.endsWith('.md')) {
    e.preventDefault()
    load_file(pathPart.slice(0, -3))
  } else if (!/^https?:\/\//i.test(href) && !href.startsWith('#')) {
    e.preventDefault()
    notice.value = `Workspace file reference: ${href}`
  }
}

onMounted(async () => {
  const res = await api.post('/manual-list', {})
  files.value = res.data.files || []
  if (files.value.length) load_file(files.value[0].name)
})

const escape_html = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;')

const inline = (s) => {
  let out = escape_html(s)
  out = out.replace(/`([^`]+)`/g, (m, c) => `<code>${c}</code>`)
  out = out.replace(/\*\*([^*]+)\*\*/g, (m, c) => `<strong>${c}</strong>`)
  out = out.replace(/\*([^*]+)\*/g, (m, c) => `<em>${c}</em>`)
  out = out.replace(/\[([^\]]+)\]\(([^)]+)\)/g, (m, t, u) => {
    const ext = /^https?:\/\//i.test(u) ? ' target="_blank" rel="noopener"' : ''
    return `<a href="${u}"${ext}>${t}</a>`
  })
  return out
}

const render_markdown = (md) => {
  const lines = md.split('\n')
  const out = []
  let i = 0
  let list_stack = []

  const flush_list = () => {
    while (list_stack.length) {
      out.push('</li></ul>')
      list_stack.pop()
    }
  }

  while (i < lines.length) {
    const line = lines[i]
    if (/^```/.test(line)) {
      flush_list()
      const buf = []
      i++
      while (i < lines.length && !/^```/.test(lines[i])) { buf.push(escape_html(lines[i])); i++ }
      i++
      out.push(`<pre><code>${buf.join('\n')}</code></pre>`)
      continue
    }
    const hm = line.match(/^(#{1,6})\s+(.*)$/)
    if (hm) { flush_list(); out.push(`<h${hm[1].length}>${inline(hm[2])}</h${hm[1].length}>`); i++; continue }
    if (/^\s*(---|\*\*\*)\s*$/.test(line)) { flush_list(); out.push('<hr/>'); i++; continue }
    if (/^>\s?/.test(line)) {
      flush_list()
      const buf = []
      while (i < lines.length && /^>\s?/.test(lines[i])) { buf.push(lines[i].replace(/^>\s?/, '')); i++ }
      out.push(`<blockquote>${inline(buf.join(' '))}</blockquote>`)
      continue
    }
    if (line.includes('|') && i + 1 < lines.length && /^\s*\|?[\s:|-]+\|?\s*$/.test(lines[i + 1]) && lines[i + 1].includes('-')) {
      flush_list()
      const splitRow = (r) => r.split('|').map(c => c.trim()).filter((c, idx, a) => !(idx === 0 && !c) && !(idx === a.length - 1 && !c))
      const header = splitRow(line)
      i += 2
      let t = '<table><thead><tr>' + header.map(h => `<th>${inline(h)}</th>`).join('') + '</tr></thead><tbody>'
      while (i < lines.length && lines[i].includes('|')) {
        t += '<tr>' + splitRow(lines[i]).map(c => `<td>${inline(c)}</td>`).join('') + '</tr>'
        i++
      }
      out.push(t + '</tbody></table>')
      continue
    }
    const lm = line.match(/^(\s*)([-*]|\d+[.)])\s+(.*)$/)
    if (lm) {
      const indent = lm[1].length
      const ordered = /\d/.test(lm[2])
      while (list_stack.length && list_stack[list_stack.length - 1].indent > indent) { out.push('</li></ul>'); list_stack.pop() }
      if (!list_stack.length || list_stack[list_stack.length - 1].indent < indent) {
        out.push(`<ul class="${ordered ? 'list-ordered' : ''}">`)
        list_stack.push({ indent })
      } else out.push('</li>')
      out.push(`<li>${inline(lm[3])}`)
      i++
      continue
    }
    if (/^\s*$/.test(line)) { flush_list(); i++; continue }
    flush_list()
    const buf = []
    while (i < lines.length && !/^\s*$/.test(lines[i]) && !/^```/.test(lines[i]) && !/^#{1,6}\s/.test(lines[i]) &&
           !/^>\s?/.test(lines[i]) && !/^(\s*)([-*]|\d+[.)])\s+/.test(lines[i])) { buf.push(lines[i]); i++ }
    out.push(`<p>${inline(buf.join(' '))}</p>`)
  }
  flush_list()
  return out.join('\n')
}
</script>

<style scoped>
.manual-container { height: 100vh; display: flex; flex-direction: column; background: var(--ph-bg); }
.nav-doc-label { font-family: var(--ph-font-mono); font-size: 12px; color: #cbd5e1; }
.manual-body { flex: 1; width: 100%; overflow-y: auto; padding: 20px 20px 48px; }
.manual-notice {
  width: 100%; max-width: 880px; margin: 0 auto 12px; padding: 8px 12px;
  background: var(--ph-info-bg); border: 1px solid #bae6fd; color: var(--ph-info);
  border-radius: 6px; display: flex; justify-content: space-between; align-items: center; font-size: 13px;
}
.manual-paper {
  width: 100%; max-width: 880px; margin: 0 auto; padding: 28px 36px 44px;
  background: var(--ph-surface); border: 1px solid var(--ph-border); border-radius: 8px;
}
.manual-content { line-height: 1.72; font-size: 15px; color: var(--ph-ink); }
.manual-content :deep(h1) { font-size: 25px; border-bottom: 1px solid var(--ph-border); padding-bottom: 8px; margin: 24px 0 14px; }
.manual-content :deep(h1:first-child) { margin-top: 0; }
.manual-content :deep(h2) { font-size: 19px; border-bottom: 1px solid var(--ph-surface-3); padding-bottom: 5px; margin: 24px 0 12px; }
.manual-content :deep(h3) { font-size: 16px; margin: 20px 0 8px; }
.manual-content :deep(code) { font-size: 13px; background: var(--ph-surface-3); color: var(--ph-kw); padding: 1px 5px; border-radius: 3px; }
.manual-content :deep(pre) { background: var(--ph-surface-2); border: 1px solid var(--ph-border); border-radius: 6px; padding: 12px 14px; overflow-x: auto; margin: 12px 0; }
.manual-content :deep(pre code) { background: none; color: var(--ph-ink); padding: 0; line-height: 1.5; }
.manual-content :deep(table) { border-collapse: collapse; margin: 12px 0; width: 100%; }
.manual-content :deep(th), .manual-content :deep(td) { border: 1px solid var(--ph-border); padding: 6px 10px; font-size: 13.5px; }
.manual-content :deep(th) { background: var(--ph-surface-2); }
.manual-content :deep(blockquote) { border-left: 3px solid var(--ph-accent); margin: 12px 0; padding: 4px 14px; color: var(--ph-ink-2); background: var(--ph-surface-2); }
.manual-content :deep(hr) { margin: 22px 0; border-top: 1px solid var(--ph-border); }
.manual-content :deep(ul), .manual-content :deep(ol) { padding-left: 22px; margin: 8px 0; }
.manual-content :deep(a) { color: var(--ph-accent); text-decoration: none; }
.manual-content :deep(a:hover) { text-decoration: underline; }
.loading-state, .empty-state { display: flex; flex-direction: column; align-items: center; justify-content: center; height: 100%; gap: 10px; color: var(--ph-ink-muted); }
</style>
