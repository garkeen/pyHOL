import { ref, onBeforeUnmount } from 'vue'

/**
 * Long-press drag-and-drop list reordering composable.
 * Hold any non-control part of an item (~180ms, or 65ms on [data-drag-handle])
 * and move vertically to drop at a new position.
 */
export function useLongPressDrag({
  getListElement,
  getScrollElement,
  onReorder,
  holdDelayMs = 180,
  handleDelayMs = 65,
}) {
  const holdingIndex = ref(-1)
  const draggingIndex = ref(-1)
  const dropSlot = ref(-1)

  let warmTimer = null
  let holdTimer = null
  let rafId = null
  let startX = 0
  let startY = 0
  let lastY = 0
  let activeCandidate = -1
  let suppressClick = false
  let suppressTimer = null

  const IGNORE = 'button, a, input, textarea, select, option, label, .edit-section, .prove-section, [data-no-drag]'

  const clearTimers = () => {
    clearTimeout(warmTimer)
    clearTimeout(holdTimer)
    if (rafId) cancelAnimationFrame(rafId)
    warmTimer = holdTimer = rafId = null
  }

  const resetState = () => {
    clearTimers()
    window.removeEventListener('pointermove', onPointerMove)
    window.removeEventListener('pointerup', onPointerUp)
    window.removeEventListener('pointercancel', resetState)
    window.removeEventListener('keydown', onKeyDown)
    document.body.classList.remove('ph-dragging-body')
    holdingIndex.value = -1
    draggingIndex.value = -1
    dropSlot.value = -1
    activeCandidate = -1
  }

  const computeDropSlot = (clientY) => {
    const listEl = getListElement && getListElement()
    if (!listEl) return -1
    const rows = Array.from(listEl.querySelectorAll('[data-drag-index]'))
    if (!rows.length) return -1
    for (const row of rows) {
      const rect = row.getBoundingClientRect()
      const idx = Number(row.dataset.dragIndex)
      if (clientY < rect.top + rect.height / 2) return idx
    }
    return Number(rows[rows.length - 1].dataset.dragIndex) + 1
  }

  const autoScroll = () => {
    if (draggingIndex.value < 0) {
      rafId = null
      return
    }
    const scroller = getScrollElement && getScrollElement()
    if (scroller) {
      const rect = scroller.getBoundingClientRect()
      const zone = 44
      let delta = 0
      if (lastY < rect.top + zone) delta = -Math.ceil(4 + ((rect.top + zone - lastY) / zone) * 10)
      else if (lastY > rect.bottom - zone) delta = Math.ceil(4 + ((lastY - (rect.bottom - zone)) / zone) * 10)
      if (delta) {
        scroller.scrollTop += delta
        dropSlot.value = computeDropSlot(lastY)
      }
    }
    rafId = requestAnimationFrame(autoScroll)
  }

  const onPointerMove = (e) => {
    lastY = e.clientY
    if (draggingIndex.value < 0) {
      if (Math.hypot(e.clientX - startX, e.clientY - startY) > 8) resetState()
      return
    }
    e.preventDefault()
    dropSlot.value = computeDropSlot(e.clientY)
  }

  const onPointerUp = () => {
    const from = draggingIndex.value
    const slot = dropSlot.value
    resetState()
    if (from < 0) return

    suppressClick = true
    clearTimeout(suppressTimer)
    suppressTimer = setTimeout(() => { suppressClick = false }, 80)

    if (slot !== -1 && slot !== from && slot !== from + 1) {
      onReorder(from, slot > from ? slot - 1 : slot)
    }
  }

  const onKeyDown = (e) => {
    if (e.key === 'Escape') resetState()
  }

  const onItemPointerDown = (index, e) => {
    if (e.button !== 0 && e.pointerType === 'mouse') return
    if (e.target && e.target.closest(IGNORE)) return

    resetState()
    activeCandidate = index
    startX = e.clientX
    startY = lastY = e.clientY
    const delay = e.target && e.target.closest('[data-drag-handle]') ? handleDelayMs : holdDelayMs

    window.addEventListener('pointermove', onPointerMove, { passive: false })
    window.addEventListener('pointerup', onPointerUp)
    window.addEventListener('pointercancel', resetState)
    window.addEventListener('keydown', onKeyDown)

    warmTimer = setTimeout(() => {
      if (activeCandidate === index && draggingIndex.value < 0) holdingIndex.value = index
    }, 65)

    holdTimer = setTimeout(() => {
      if (activeCandidate !== index) return
      holdingIndex.value = -1
      draggingIndex.value = index
      window.getSelection?.()?.removeAllRanges()
      document.body.classList.add('ph-dragging-body')
      dropSlot.value = computeDropSlot(lastY)
      rafId = requestAnimationFrame(autoScroll)
    }, delay)
  }

  const consumeClickSuppression = () => {
    if (!suppressClick) return false
    suppressClick = false
    return true
  }

  onBeforeUnmount(() => {
    resetState()
    clearTimeout(suppressTimer)
  })

  return {
    holdingIndex,
    draggingIndex,
    dropSlot,
    onItemPointerDown,
    consumeClickSuppression,
  }
}
