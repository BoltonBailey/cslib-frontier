// Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Samuel Schlesinger
//
// Interactive CS playgrounds: shell router, theme sync, accessible tablist, and link helpers.
"use strict";

(function () {
  const metaEl = document.getElementById("playground-meta");
  const meta = metaEl ? JSON.parse(metaEl.textContent) : {
    sha: "main", time: 0, repoUrl: "https://github.com/cslib-community/cslib-frontier",
    apiRoot: "../", guideRoot: "../guide/",
  };

  const esc = (s) => String(s).replace(/[&<>"']/g, (c) =>
    ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));

  function apiLink(modulePath, declName, label) {
    const clean = modulePath.replace(/\.lean$/, "");
    const frag = declName ? `#${encodeURIComponent(declName)}` : "";
    const href = `${meta.apiRoot}${clean}.html${frag}`;
    const tip = declName ? `${declName} (${clean}.lean)` : `${clean}.lean`;
    return `<a href="${esc(href)}" title="${esc(tip)}"><code>${esc(label || declName || clean)}</code></a>`;
  }

  function guideLink(chapterPath, label) {
    const href = `${meta.guideRoot}${chapterPath}`;
    return `<a href="${esc(href)}">${esc(label)}</a>`;
  }

  async function copyText(button, text, doneLabel) {
    if (!button.dataset.origHtml) button.dataset.origHtml = button.innerHTML;
    if (button._copyTimer) clearTimeout(button._copyTimer);
    try {
      if (navigator.clipboard && navigator.clipboard.writeText) {
        await navigator.clipboard.writeText(text);
      } else {
        const ta = document.createElement("textarea");
        ta.value = text;
        ta.style.position = "fixed";
        ta.style.opacity = "0";
        document.body.appendChild(ta);
        ta.select();
        const ok = document.execCommand("copy");
        ta.remove();
        if (!ok) throw new Error("Copy command rejected");
      }
      button.textContent = doneLabel || "Copied!";
    } catch (_e) {
      button.textContent = "Copy failed";
    }
    button._copyTimer = setTimeout(() => {
      button.innerHTML = button.dataset.origHtml;
      button._copyTimer = null;
    }, 1600);
  }

  // ---- Theme sync with tools/viz (`localStorage("viz-theme")`) & site-shell (`theme`) ---------
  function initTheme() {
    let saved = null;
    try { saved = localStorage.getItem("viz-theme") || localStorage.getItem("theme"); } catch (_e) { /* blocked */ }
    if (saved === "light" || saved === "dark") {
      document.documentElement.dataset.theme = saved;
    }
    const btn = document.getElementById("theme-toggle");
    if (btn) {
      btn.onclick = () => {
        const dark = getComputedStyle(document.documentElement).colorScheme.includes("dark");
        const next = dark ? "light" : "dark";
        document.documentElement.dataset.theme = next;
        try {
          localStorage.setItem("viz-theme", next);
          localStorage.setItem("theme", next);
        } catch (_e) { /* ignore */ }
        if (typeof Event === "function" && document.dispatchEvent) {
          document.dispatchEvent(new Event("themechange"));
        }
      };
    }
  }

  // ---- Hash routing (`#lab=sql|reductions|sat|streaming|matching&preset=...`) -----------------
  const LABS = [
    { id: "sql", title: "3-Valued Bag SQL", mod: window.PlaygroundSQL },
    { id: "reductions", title: "Karp Reductions", mod: window.PlaygroundReductions },
    { id: "sat", title: "CDCL & LRAT", mod: window.PlaygroundSAT },
    { id: "streaming", title: "Count-Min Sketch", mod: window.PlaygroundStreaming },
    { id: "matching", title: "Stable Matching", mod: window.PlaygroundMatching },
  ];

  function safeDecode(s) {
    try { return decodeURIComponent(s); } catch (_e) { return null; }
  }

  function parseHash() {
    const out = Object.create(null);
    const raw = location.hash.replace(/^#/, "");
    for (const part of raw.split("&")) {
      if (!part) continue;
      const eq = part.indexOf("=");
      const k = safeDecode(eq < 0 ? part : part.slice(0, eq));
      const v = eq < 0 ? "" : safeDecode(part.slice(eq + 1));
      if (k !== null && v !== null) out[k] = v;
    }
    return out;
  }

  function writeHash(lab, preset) {
    const parts = [`lab=${encodeURIComponent(lab)}`];
    if (preset) parts.push(`preset=${encodeURIComponent(preset)}`);
    const next = "#" + parts.join("&");
    if (location.hash !== next) {
      try { history.replaceState(null, "", next); } catch (_e) { location.hash = next; }
    }
  }

  const ctx = {
    meta,
    esc,
    apiLink,
    guideLink,
    copyText,
    leanWebUrl: window.PlaygroundSnippets.leanWebUrl,
    snippets: window.PlaygroundSnippets.SNIPPETS,
    setPresetHash: writeHash,
  };

  const mounted = new Map();
  let activeLab = null;

  function activateLab(labId, presetId, updateUrl, focusTab) {
    const entry = LABS.find((l) => l.id === labId) || LABS[0];
    activeLab = entry.id;

    document.querySelectorAll("[role='tab'][data-lab]").forEach((tab) => {
      const sel = tab.dataset.lab === entry.id;
      tab.setAttribute("aria-selected", sel ? "true" : "false");
      tab.tabIndex = sel ? 0 : -1;
      if (sel && focusTab) tab.focus();
    });

    const panel = document.getElementById("lab-panel");
    panel.setAttribute("aria-labelledby", `tab-${entry.id}`);

    // Lazily instantiate and reuse each sandbox's controller so edits survive tab switches.
    if (!mounted.has(entry.id)) {
      const host = document.createElement("div");
      host.dataset.labHost = entry.id;
      panel.appendChild(host);
      mounted.set(entry.id, { host, ctrl: entry.mod.mount(host, ctx) });
    }
    for (const [id, item] of mounted.entries()) {
      item.host.hidden = id !== entry.id;
    }
    const cur = mounted.get(entry.id);
    cur.ctrl.selectPreset(presetId || null);
    if (updateUrl) writeHash(entry.id, presetId || null);
  }

  function initTabs() {
    const tabs = Array.from(document.querySelectorAll("[role='tab'][data-lab]"));
    tabs.forEach((tab, idx) => {
      tab.addEventListener("click", () => activateLab(tab.dataset.lab, null, true, false));
      tab.addEventListener("keydown", (ev) => {
        let nextIdx = -1;
        if (ev.key === "ArrowRight") nextIdx = (idx + 1) % tabs.length;
        else if (ev.key === "ArrowLeft") nextIdx = (idx - 1 + tabs.length) % tabs.length;
        else if (ev.key === "Home") nextIdx = 0;
        else if (ev.key === "End") nextIdx = tabs.length - 1;
        if (nextIdx >= 0) {
          ev.preventDefault();
          activateLab(tabs[nextIdx].dataset.lab, null, true, true);
        }
      });
    });
  }

  function initFooter() {
    const el = document.getElementById("build-stamp");
    if (!el) return;
    const shortSha = String(meta.sha || "main").slice(0, 12);
    const when = meta.time
      ? " (" + new Date(meta.time * 1000).toLocaleString("en-US",
          { month: "short", day: "numeric", year: "numeric", hour: "2-digit", minute: "2-digit", timeZone: "UTC" }) + " UTC)"
      : "";
    el.innerHTML = `Built from <a href="${esc(meta.repoUrl)}/commit/${esc(meta.sha)}"><code>${esc(shortSha)}</code></a>${esc(when)} by <code>tools/playground/build.py</code>.`;
  }

  initTheme();
  initTabs();
  initFooter();

  const initial = parseHash();
  activateLab(initial.lab || "sql", initial.preset || null, false, false);

  window.addEventListener("hashchange", () => {
    const h = parseHash();
    if (h.lab && (h.lab !== activeLab || h.preset)) {
      activateLab(h.lab, h.preset || null, false, false);
    }
  });
})();
