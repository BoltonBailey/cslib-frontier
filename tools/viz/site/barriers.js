// Formal Complexity-Barrier Dashboard (zero dependencies; uses V from viz.js).
"use strict";

(() => {
  const { data, int, esc, highlightLean, modPath, apiDecl, apiRef, source } = V;
  V.header("Barriers");

  const B = data.barriers || { pillars: [], summary: {}, matrix: [], barriers: [], bib: {}, reviews: {} };
  const PILLARS = B.pillars || [];
  const ITEMS = B.barriers || [];
  const PILLAR_BY_KEY = new Map(PILLARS.map((p) => [p.key, p]));
  const BY_ID = new Map(ITEMS.map((item, idx) => [item.id, idx]));

  const pillarsEl = document.getElementById("bar-pillars");
  const matrixBody = document.getElementById("bar-matrix-body");
  const resetBtn = document.getElementById("bar-reset");
  const qInput = document.getElementById("bar-q");
  const pillarSel = document.getElementById("bar-pillar-sel");
  const sepSel = document.getElementById("bar-sep-sel");
  const statsEl = document.getElementById("bar-stats");
  const listEl = document.getElementById("bar-list");
  const detailEl = document.getElementById("bar-detail");

  const state = {
    pillar: "",
    sep: "",
    q: "",
    sel: null,
  };

  // Populate dropdowns.
  PILLARS.forEach((p) => {
    const opt = document.createElement("option");
    opt.value = p.key;
    opt.textContent = `${p.label} (${p.count})`;
    pillarSel.appendChild(opt);
  });
  (B.matrix || []).forEach((row) => {
    const opt = document.createElement("option");
    opt.value = row.separation;
    opt.textContent = `${row.separation} (${row.total})`;
    sepSel.appendChild(opt);
  });

  function pillarDot(key) {
    const p = PILLAR_BY_KEY.get(key);
    const accent = p && /^--[a-z0-9-]+$/i.test(p.accent || "") ? `var(${esc(p.accent)})` : "var(--other)";
    return `<span class="bar-dot" style="background:${accent}"></span>`;
  }

  function renderPillarTiles() {
    pillarsEl.innerHTML = PILLARS.map((p) => {
      const pressed = state.pillar === p.key;
      return `<button type="button" class="card tile tile-link bar-pillar-tile" ` +
        `data-pillar="${esc(p.key)}" aria-pressed="${pressed}" style="--accent:var(${esc(p.accent)})">` +
        `<div class="label"><span>${esc(p.label)}</span><span class="tile-go" aria-hidden="true">→</span></div>` +
        `<div class="value num">${int(p.count)}</div>` +
        `<div class="delta num"><b>${int(p.theorems)}</b> formalized theorems</div>` +
        `<div class="note">${esc(p.description)}</div>` +
        `</button>`;
    }).join("");
    pillarsEl.querySelectorAll("[data-pillar]").forEach((btn) => {
      btn.onclick = () => {
        const key = btn.getAttribute("data-pillar") || "";
        state.pillar = state.pillar === key ? "" : key;
        pillarSel.value = state.pillar;
        renderAll(true);
      };
    });
  }

  function renderMatrix() {
    const keys = PILLARS.map((p) => p.key);
    matrixBody.innerHTML = (B.matrix || []).map((row) => {
      const cells = keys.map((k) => {
        const n = (row.counts && row.counts[k]) || 0;
        if (!n) return `<td class="r bar-cell-zero">—</td>`;
        const active = state.pillar === k && state.sep === row.separation;
        return `<td class="r"><button type="button" class="bar-cell-btn" ` +
          `data-p="${esc(k)}" data-s="${esc(row.separation)}" aria-pressed="${active}">${int(n)}</button></td>`;
      }).join("");
      return `<tr><td><b>${esc(row.separation)}</b></td>${cells}<td class="r num"><b>${int(row.total)}</b></td></tr>`;
    }).join("");
    matrixBody.querySelectorAll(".bar-cell-btn").forEach((btn) => {
      btn.onclick = () => {
        const p = btn.getAttribute("data-p") || "";
        const s = btn.getAttribute("data-s") || "";
        if (state.pillar === p && state.sep === s) {
          state.pillar = "";
          state.sep = "";
        } else {
          state.pillar = p;
          state.sep = s;
        }
        pillarSel.value = state.pillar;
        sepSel.value = state.sep;
        renderAll(true);
      };
    });
  }

  function pushHash() {
    V.setHash({
      pillar: state.pillar,
      sep: state.sep,
      q: state.q.trim(),
      sel: state.sel != null && ITEMS[state.sel] ? ITEMS[state.sel].id : "",
    });
  }

  function renderDetail(idx, updateUrl) {
    if (idx == null || !ITEMS[idx]) {
      detailEl.innerHTML = `<p class="empty">Select a barrier entry to inspect its formal Lean statements.</p>`;
      return;
    }
    state.sel = idx;
    const item = ITEMS[idx];
    const p = PILLAR_BY_KEY.get(item.pillar) || { label: item.pillar, escapes: [] };
    const revInfo = (B.reviews && B.reviews[item.review]) || { label: item.review || "Recorded", desc: "" };
    const modHref = item.module ? `modules.html#m=${encodeURIComponent(item.module)}` : "";
    const srcHref = item.module ? source(`${modPath(item.module)}.lean`) : "";
    const resHref = item.result_id ? `results.html#r=${encodeURIComponent(item.result_id)}` : "";

    const thmsHtml = (item.theorems || []).map((t) => {
      const fullMod = t.module ? `CslibFrontier.${t.module}` : "";
      const tSrc = t.module ? source(`${modPath(t.module)}.lean`, t.line || undefined) : "";
      const tApi = fullMod ? apiDecl(fullMod, t.name) : "";
      return `<div class="bar-thm">` +
        `<div class="bar-thm-head"><code style="font-weight:600">${esc(t.name)}</code>` +
        `<span class="small">${tSrc ? `<a href="${esc(tSrc)}">source${t.line ? `#L${t.line}` : ""}</a>` : ""}` +
        `${tSrc && tApi ? " · " : ""}${tApi ? `<a href="${esc(tApi)}">API</a>` : ""}</span></div>` +
        (t.sig ? `<pre class="bar-sig"><code>${highlightLean(t.sig)}</code></pre>` : "") +
        `</div>`;
    }).join("");

    const citesHtml = (item.sources || []).length
      ? `<ul class="bar-escape-list">` + item.sources.map((s) => {
          const bk = s[0] || "", thm = s[1] || "", loc = s[2] || "";
          const ref = B.bib && B.bib[bk];
          const head = ref
            ? `<a href="${esc(apiRef(bk))}"><b>${esc(ref.authors || bk)}</b>${ref.year ? ` (${esc(ref.year)})` : ""}</a> — ${esc(ref.title || "")}`
            : `<code>${esc(bk)}</code>`;
          const metaStr = [thm, loc].filter(Boolean).map(esc).join(" · ");
          return `<li>${head}${metaStr ? `<div class="small muted">${metaStr}</div>` : ""}</li>`;
        }).join("") + `</ul>`
      : `<p class="small muted" style="margin:4px 0 0">Direct module formalization in <code>CslibFrontier</code> (see module docstring for references).</p>`;

    const testsHtml = (item.tests || []).length
      ? `<div class="bar-pills" style="margin-top:6px">` + item.tests.map((tf) =>
          `<a class="bar-pill" href="${esc(source(tf))}"><code>${esc(tf)}</code></a>`
        ).join("") + `</div>`
      : "";

    const escapes = p.escapes || [];
    const escapesHtml = escapes.length
      ? `<div class="bar-escape-box"><div class="small" style="font-weight:650">Formalized escapes &amp; routes past ${esc(p.label)}</div>` +
        `<ul class="bar-escape-list">` + escapes.map((e) => {
          const href = e.result_id
            ? `results.html#r=${encodeURIComponent(e.result_id)}`
            : `modules.html#m=${encodeURIComponent(e.module)}`;
          return `<li><a href="${esc(href)}"><b>${esc(e.label)}</b></a><div class="small muted">${esc(e.note)}</div></li>`;
        }).join("") + `</ul></div>`
      : "";

    detailEl.innerHTML =
      `<div class="bar-pills">` +
        `<span class="bar-pill">${pillarDot(item.pillar)}${esc(p.label)}</span>` +
        `<span class="bar-pill">${esc(revInfo.label)}</span>` +
        (item.separations || []).map((s) => `<span class="bar-pill">${esc(s)}</span>`).join("") +
      `</div>` +
      `<h2 style="margin:0;font-size:18px;line-height:1.3">${esc(item.title)}</h2>` +
      `<div class="small">` +
        (item.module ? `Module: <a href="${esc(modHref)}"><code>CslibFrontier.${esc(item.module)}</code></a> · <a href="${esc(srcHref)}">Source</a>` : "") +
        (resHref ? ` · <a href="${esc(resHref)}">Registered result</a>` : "") +
      `</div>` +
      (item.scope ? `<p class="small" style="margin:0;line-height:1.5">${esc(item.scope)}</p>` : "") +
      `<div><div class="small" style="font-weight:650;margin-bottom:6px">Formalized Lean statements (${int((item.theorems || []).length)})</div>${thmsHtml || '<p class="small muted">See linked module for theorem statements.</p>'}</div>` +
      `<div><div class="small" style="font-weight:650">Primary sources &amp; review</div>${citesHtml}${item.review_note ? `<p class="small muted" style="margin:6px 0 0">${esc(item.review_note)}</p>` : ""}${testsHtml}</div>` +
      escapesHtml;

    listEl.querySelectorAll(".bar-row").forEach((btn) => {
      btn.setAttribute("aria-selected", String(Number(btn.dataset.idx) === idx));
    });
    if (updateUrl) pushHash();
  }

  function renderAll(updateUrl) {
    renderPillarTiles();
    renderMatrix();
    const ql = state.q.trim().toLowerCase();
    const matches = [];
    ITEMS.forEach((item, idx) => {
      if (state.pillar && item.pillar !== state.pillar) return;
      if (state.sep && !(item.separations || []).includes(state.sep)) return;
      if (ql) {
        const hay = [
          item.title,
          item.module,
          item.scope,
          item.topic,
          ...(item.separations || []),
          ...(item.theorems || []).map((t) => `${t.name} ${t.sig || ""}`),
          ...(item.sources || []).map((s) => s.join(" ")),
        ].join(" ").toLowerCase();
        if (!ql.split(/\s+/).every((tok) => hay.includes(tok))) return;
      }
      matches.push({ item, idx });
    });

    resetBtn.hidden = !(state.pillar || state.sep || state.q.trim());
    statsEl.textContent = `${int(matches.length)} of ${int(ITEMS.length)} formalized barrier entries`;

    if (!matches.length) {
      listEl.innerHTML = `<p class="empty" style="padding:16px">No barrier entries match the current filters.</p>`;
      detailEl.innerHTML = `<p class="empty">Clear filters to inspect formalized barriers.</p>`;
      if (updateUrl) pushHash();
      return;
    }

    listEl.innerHTML = matches.map(({ item, idx }) => {
      const p = PILLAR_BY_KEY.get(item.pillar) || { short: item.pillar };
      const selected = state.sel === idx;
      return `<button type="button" class="bar-row" role="option" data-idx="${idx}" aria-selected="${selected}">` +
        `<div class="bar-row-title">${esc(item.title)}</div>` +
        `<div class="small muted mono">${esc(item.module || "")}</div>` +
        `<div class="bar-pills">` +
          `<span class="bar-pill">${pillarDot(item.pillar)}${esc(p.short)}</span>` +
          `<span class="bar-pill">${int((item.theorems || []).length)} thm</span>` +
          (item.separations || []).slice(0, 2).map((s) => `<span class="bar-pill">${esc(s)}</span>`).join("") +
        `</div></button>`;
    }).join("");

    listEl.querySelectorAll(".bar-row").forEach((btn) => {
      btn.onclick = () => {
        renderDetail(Number(btn.dataset.idx), true);
        if (window.innerWidth <= 960) detailEl.scrollIntoView({ behavior: "smooth", block: "start" });
      };
    });

    if (state.sel == null || !matches.some((m) => m.idx === state.sel)) {
      renderDetail(matches[0].idx, false);
    } else {
      renderDetail(state.sel, false);
    }
    if (updateUrl) pushHash();
  }

  qInput.addEventListener("input", () => {
    state.q = qInput.value;
    renderAll(true);
  });
  pillarSel.onchange = () => {
    state.pillar = pillarSel.value;
    renderAll(true);
  };
  sepSel.onchange = () => {
    state.sep = sepSel.value;
    renderAll(true);
  };
  resetBtn.onclick = () => {
    state.pillar = "";
    state.sep = "";
    state.q = "";
    qInput.value = "";
    pillarSel.value = "";
    sepSel.value = "";
    renderAll(true);
  };

  const KNOWN_SEPS = new Set((B.matrix || []).map((row) => row.separation));

  function applyHash() {
    const h = V.getHash();
    state.pillar = h.pillar && PILLAR_BY_KEY.has(h.pillar) ? h.pillar : "";
    state.sep = h.sep && KNOWN_SEPS.has(h.sep) ? h.sep : "";
    state.q = h.q || "";
    state.sel = h.sel && BY_ID.has(h.sel) ? BY_ID.get(h.sel) : null;
    pillarSel.value = state.pillar;
    sepSel.value = state.sep;
    qInput.value = state.q;
    renderAll(false);
  }

  applyHash();
  window.addEventListener("hashchange", applyHash);
})();
