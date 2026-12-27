export const toStr = (v) => {
  if (typeof v === 'string') return v
  if (Array.isArray(v)) {
    return v.map(item => (item && item.text ? item.text : String(item))).join('\n')
  }
  return v == null ? '' : String(v)
}

export const formatArgs = (args) =>
  Array.isArray(args) ? args.map(a => "'" + String(a).replace(/^'+/, '')).join(', ') : ''

export const parseArgs = (s) =>
  String(s || '')
    .replace(/,/g, ' ')
    .split(/\s+/)
    .map(a => a.replace(/^'+/, '').trim())
    .filter(Boolean)
