import { defineConfig } from 'vitepress'

// https://vitepress.dev/reference/site-config
export default defineConfig({
  // Project site served from https://paperbenni-bot.github.io/cadical-rust/
  base: '/cadical-rust/',
  title: 'cadical-rust',
  description:
    'A complete Rust port of the CaDiCaL SAT solver — same CLI, same C APIs (plus a C++ ABI shim), zero C/C++ linked.',
  lang: 'en-US',
  cleanUrls: true,
  // The repo README is for GitHub visitors, not a site page; likewise the
  // upstream CaDiCaL documents that live at the repo root.
  srcExclude: [
    'README.md',
    'NEWS.md',
    'BUILD.md',
    'CONTRIBUTING.md',
    'PORT_PROGRESS.md',
    'bench/**/*.md',
  ],
  // ECharts is used by the benchmark bar chart (see theme/BenchChart.vue);
  // bundle it for SSR instead of externalizing (VitePress build requirement).
  vite: {
    ssr: {
      noExternal: ['echarts', 'zrender', 'vue-echarts'],
    },
    optimizeDeps: {
      include: ['echarts', 'zrender', 'vue-echarts'],
    },
  },
  themeConfig: {
    nav: [
      { text: 'Home', link: '/' },
      { text: 'Architecture', link: '/architecture' },
      { text: 'Porting insights', link: '/insights' },
      { text: 'Building & usage', link: '/building' },
      { text: 'Benchmarks', link: '/benchmarks' },
      { text: 'GitHub', link: 'https://github.com/paperbenni-bot/cadical-rust' },
      { text: 'Upstream CaDiCaL', link: 'https://github.com/arminbiere/cadical' },
    ],
    socialLinks: [
      { icon: 'github', link: 'https://github.com/paperbenni-bot/cadical-rust' },
    ],
    footer: {
      message: 'Rust port of CaDiCaL (MIT). Upstream CaDiCaL lives at github.com/arminbiere/cadical.',
      copyright: 'paperbenni-bot',
    },
  },
})
