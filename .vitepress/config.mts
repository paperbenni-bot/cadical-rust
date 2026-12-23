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
  themeConfig: {
    nav: [
      { text: 'Home', link: '/' },
      { text: 'Architecture', link: '/architecture' },
      { text: 'Porting insights', link: '/insights' },
      { text: 'Building & usage', link: '/building' },
      {
        text: 'Benchmarks',
        link: 'https://paperbenni-bot.github.io/cadical#benchmarks',
      },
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
