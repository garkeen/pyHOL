<template>
  <div class="home-shell">
    <AppNavbar />

    <main class="home-main">
      <header class="home-hero">
        <div class="hero-brand">
          <img src="/logo.svg" alt="pyHOL" width="44" height="44" class="hero-logo" />
          <h1 class="hero-title">pyHOL</h1>
        </div>
        <p class="hero-subtitle">
          Interactive Higher-Order Logic theorem proving, theory editing, and Hoare program verification in the browser.
        </p>
      </header>

      <div class="cards-grid">
        <router-link :to="{ name: 'editor' }" class="hub-card">
          <h2>Theory Editor</h2>
          <p>Browse and edit <code>.pyhol</code> theories, inspect generated definitions and datatypes, and prove theorems interactively.</p>
          <span class="hub-cta">Open Theory Editor →</span>
        </router-link>

        <router-link :to="{ name: 'program' }" class="hub-card">
          <h2>Program Verification</h2>
          <p>Verify imperative <code>.imp</code> programs against pre/post specifications and discharge verification conditions.</p>
          <span class="hub-cta">Open Program IDE →</span>
        </router-link>

        <router-link :to="{ name: 'manual' }" class="hub-card">
          <h2>Manual</h2>
          <p>Read the documentation on HOL logic, the 15-primitive kernel, computation macros, tactics, and methods.</p>
          <span class="hub-cta">Browse Manual →</span>
        </router-link>
      </div>
    </main>
  </div>
</template>

<script setup>
import AppNavbar from '../components/AppNavbar.vue'
</script>

<style scoped>
.home-shell { min-height: 100vh; display: flex; flex-direction: column; background: var(--ph-bg); }
.home-main { max-width: 960px; width: 100%; margin: 0 auto; padding: 64px 24px; }
.home-hero { text-align: center; max-width: 600px; margin: 0 auto 44px; }
.hero-brand { display: inline-flex; align-items: center; justify-content: center; gap: 12px; margin-bottom: 10px; }
.hero-logo { display: block; border-radius: 10px; }
.hero-title { font-size: 40px; font-weight: 700; letter-spacing: -0.02em; color: var(--ph-ink); margin: 0; }
.hero-subtitle { font-size: 15.5px; color: var(--ph-ink-2); margin: 0; line-height: 1.6; }

.cards-grid { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 18px; }
@media (max-width: 820px) { .cards-grid { grid-template-columns: 1fr; } }

.hub-card {
  display: flex;
  flex-direction: column;
  padding: 22px;
  background: var(--ph-surface);
  border: 1px solid var(--ph-border);
  border-radius: 8px;
  text-decoration: none;
  color: inherit;
}
.hub-card:hover { border-color: var(--ph-accent); }
.hub-card h2 { font-size: 17px; font-weight: 600; color: var(--ph-ink); margin: 0 0 8px; }
.hub-card p { font-size: 13.5px; color: var(--ph-ink-muted); line-height: 1.55; margin: 0 0 16px; flex: 1; }
.hub-card code { font-size: 12px; color: var(--ph-kw); }
.hub-cta { font-size: 13px; font-weight: 600; color: var(--ph-accent); }
</style>
