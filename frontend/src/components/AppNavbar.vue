<template>
  <header class="ph-navbar">
    <div class="ph-nav-left">
      <slot name="left" />
      <router-link :to="{ name: 'main' }" class="ph-brand">
        <img src="/logo.svg" alt="" width="20" height="20" class="ph-brand-logo" />
        <span>pyHOL</span>
      </router-link>
      <nav class="ph-nav-links" aria-label="Workspace views">
        <router-link :to="{ name: 'editor' }" class="ph-nav-link" active-class="active">Theories</router-link>
        <router-link :to="{ name: 'program' }" class="ph-nav-link" active-class="active">Program IDE</router-link>
        <router-link :to="{ name: 'manual' }" class="ph-nav-link" active-class="active">Manual</router-link>
      </nav>
    </div>
    <div class="ph-nav-right">
      <slot name="right" />
    </div>
  </header>
</template>

<style scoped>
.ph-navbar {
  height: 44px;
  background: #18212f;
  color: #f1f5f9;
  display: flex;
  align-items: center;
  justify-content: space-between;
  padding: 0 14px;
  border-bottom: 1px solid #0f172a;
  flex-shrink: 0;
  gap: 12px;
}

.ph-nav-left, .ph-nav-right {
  display: flex;
  align-items: center;
  gap: 10px;
  min-width: 0;
}

.ph-brand {
  display: inline-flex;
  align-items: center;
  gap: 7px;
  color: #fff;
  text-decoration: none;
  font-weight: 700;
  font-size: 15px;
  letter-spacing: -0.01em;
}
.ph-brand-logo { display: block; flex-shrink: 0; border-radius: 5px; box-shadow: 0 0 0 1px rgba(255, 255, 255, 0.16); }

.ph-nav-links {
  display: flex;
  align-items: center;
  gap: 2px;
  margin-left: 4px;
  padding-left: 10px;
  border-left: 1px solid rgba(255, 255, 255, 0.14);
}

.ph-nav-link {
  color: #94a3b8;
  text-decoration: none;
  font-size: 13px;
  font-weight: 500;
  padding: 4px 9px;
  border-radius: 5px;
}

.ph-nav-link:hover { color: #f8fafc; background: rgba(255, 255, 255, 0.08); }
.ph-nav-link.active { color: #fff; background: rgba(255, 255, 255, 0.14); }

@media (max-width: 600px) { .ph-nav-links { display: none; } }
</style>
