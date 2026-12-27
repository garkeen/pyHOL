<template>
  <div id="app">
    <router-view />
  </div>
</template>

<style>
.keyword { font-weight: 700; color: var(--ph-kw); }
.math-text { font-family: MathJax_Main, var(--ph-font-mono); }
.math-text-italic { font-family: MathJax_Math-italic, var(--ph-font-mono); }
.item-text { font-family: var(--ph-font-mono); }
.selected { background-color: var(--ph-accent-soft); }
.selected-fact { background-color: var(--ph-warn-bg); }
</style>
