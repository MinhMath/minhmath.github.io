'use strict';
(() => {
  const key = 'nhat-minh-doan:theme';
  const root = document.documentElement;
  const system = window.matchMedia('(prefers-color-scheme: dark)');
  let preference;
  let toggle;

  try {
    preference = localStorage.getItem(key);
  } catch (error) {}

  function apply() {
    const night = preference === 'night' || (preference !== 'day' && system.matches);
    root.dataset.theme = night ? 'night' : 'day';
    if (toggle) {
      toggle.textContent = night ? 'Day mode' : 'Night mode';
      toggle.setAttribute('aria-label', night ? 'Switch to day mode' : 'Switch to night mode');
    }
  }

  apply();
  system.addEventListener('change', apply);
  window.addEventListener('storage', event => {
    if (event.key === key || event.key === null) {
      preference = event.newValue;
      apply();
    }
  });

  document.addEventListener('DOMContentLoaded', () => {
    toggle = document.createElement('button');
    toggle.type = 'button';
    toggle.className = 'theme-toggle';
    toggle.addEventListener('click', () => {
      preference = root.dataset.theme === 'night' ? 'day' : 'night';
      try {
        localStorage.setItem(key, preference);
      } catch (error) {}
      apply();
    });
    const header = document.querySelector('.site-header');
    if (header) {
      header.append(toggle);
    } else {
      const toolbar = document.createElement('div');
      toolbar.className = 'theme-toolbar';
      toolbar.append(toggle);
      document.body.prepend(toolbar);
    }
    apply();
  });
})();
