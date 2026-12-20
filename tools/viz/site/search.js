// Fast client-side In-Browser Theorem & Type-Signature Search (uses V + CsfTrustCard).
"use strict";

(() => {
  const { data, int, esc } = V;
  V.header("Theorem search");

  const S = data.search || { summary: {}, entries: [], bib: {}, reviews: {}, areas: [] };

  function hydrateEntries(raw) {
    if (!raw || !raw.compact) return raw.entries || [];
    const modPool = raw.mod_pool || [];
    const filePool = raw.file_pool || [];
    const testPool = (raw.test_pool || []).map((t) => ({
      path: t[0] || "",
      kind: t[1] || "",
      label: t[2] || "",
      modes: t[3] || [],
    }));
    const resPool = raw.res_pool || {};
    const STD_AXIOMS = ["propext", "Classical.choice", "Quot.sound"];

    function decodeAxiom(axCode) {
      if (axCode === 0) {
        return {
          mode: "audit_ceiling",
          axioms: STD_AXIOMS,
          guarded: false,
          standard: true,
          axiom_free: false,
          choice_free: false,
          file: "CslibFrontierTests/Axioms.lean",
          line: 1,
        };
      }
      if (axCode === 2) {
        return {
          mode: "cone_sorry",
          axioms: ["sorryAx"],
          guarded: false,
          standard: false,
          axiom_free: false,
          choice_free: false,
          file: "",
          line: 0,
        };
      }
      if (Array.isArray(axCode)) {
        const axs = axCode[0] || [];
        const allStd = axs.every((a) => STD_AXIOMS.includes(a));
        return {
          mode: "guarded",
          axioms: axs,
          guarded: true,
          standard: allStd,
          axiom_free: axs.length === 0,
          choice_free: allStd && !axs.includes("Classical.choice"),
          file: filePool[axCode[1]] || "",
          line: axCode[2] || 0,
        };
      }
      return {
        mode: "unverified",
        axioms: [],
        guarded: false,
        standard: false,
        axiom_free: false,
        choice_free: false,
        file: "",
        line: 0,
      };
    }

    return (raw.entries || []).map((row) => {
      const rid = row[4] || "";
      const rm = rid ? (resPool[rid] || []) : null;
      return {
        id: row[0],
        kind: row[1],
        name: row[2],
        title: rm ? (rm[0] || row[2]) : (row[3] || row[2]),
        result_id: rid,
        area: row[5],
        module: modPool[row[6]] || "",
        line: row[7] || 0,
        sig: row[8] || "",
        doc: row[9] || "",
        topic: rm ? (rm[1] || "") : "",
        model: row[10] || "Mathematical",
        review: rm ? (rm[2] || "recorded_located") : "unregistered",
        original: rm ? Boolean(rm[3]) : false,
        locators_verified: rm ? Boolean(rm[4]) : false,
        sources: rm ? (rm[5] || []) : [],
        registry_file: rm ? (rm[6] || "") : "",
        registry_line: rm ? (rm[7] || 0) : 0,
        review_note: rm ? (rm[8] || "") : "",
        kernel: row[11] || "",
        axiom: decodeAxiom(row[12]),
        vectors: (row[13] || []).map((i) => testPool[i]).filter(Boolean),
        nonvacuity: (row[14] || []).map((i) => testPool[i]).filter(Boolean),
        counterexamples: (row[15] || []).map((i) => testPool[i]).filter(Boolean),
      };
    });
  }

  const ENTRIES = hydrateEntries(S);
  const SUMMARY = S.summary || {};
  const PAGE_SIZE = 50;

  const qInput = document.getElementById("search-q");
  const clearBtn = document.getElementById("search-clear");
  const sortSel = document.getElementById("search-sort");
  const statsEl = document.getElementById("search-stats");
  const resultsEl = document.getElementById("search-results");
  const pagerEl = document.getElementById("search-pager");
  const detailEl = document.getElementById("search-detail");
  const kpisEl = document.getElementById("search-kpis");
  const chipBtns = Array.from(document.querySelectorAll(".filter-chip"));

  // Precompute normalized lowercase search blobs once for sub-10ms keystroke filtering.
  const INDEX = ENTRIES.map((e, idx) => {
    const sourcesText = (e.sources || []).map((s) => s.join(" ")).join(" ");
    const bibText = (e.sources || []).map((s) => {
      const b = S.bib && S.bib[s[0]];
      return b ? `${b.authors || ""} ${b.title || ""} ${b.year || ""}` : "";
    }).join(" ");
    const axioms = (e.axiom && e.axiom.axioms) || [];
    const trustScore =
      (e.result_id ? 4 : 0) +
      (e.axiom && e.axiom.guarded ? 4 : 0) +
      (e.axiom && e.axiom.axiom_free ? 2 : 0) +
      ((e.vectors && e.vectors.length) ? 3 : 0) +
      ((e.nonvacuity && e.nonvacuity.length) ? 2 : 0) +
      ((e.counterexamples && e.counterexamples.length) ? 2 : 0) +
      (e.review === "human" ? 4 : (e.review === "external_agent" || e.review === "agent" ? 2 : 0));
    return {
      idx,
      e,
      nameL: (e.name || "").toLowerCase(),
      tailL: (e.name || "").split(".").pop().toLowerCase(),
      titleL: (e.title || "").toLowerCase(),
      sigL: (e.sig || "").toLowerCase(),
      modL: (e.module || "").toLowerCase(),
      areaL: (e.area || "").toLowerCase(),
      topicL: (e.topic || "").toLowerCase(),
      modelL: (e.model || "").toLowerCase(),
      reviewL: (e.review || "").toLowerCase(),
      kindL: (e.kind || "").toLowerCase(),
      docL: (e.doc || "").toLowerCase(),
      srcL: `${sourcesText} ${bibText}`.toLowerCase(),
      axiomsL: axioms.map((a) => a.toLowerCase()),
      trustScore,
    };
  });
  const BY_ID = new Map(ENTRIES.map((e, idx) => [e.id, idx]));

  // Render summary KPI tiles.
  const kpiSpecs = [
    ["Indexed theorems", SUMMARY.total_entries || ENTRIES.length,
      `${int(SUMMARY.registered_results || 0)} registered headline results`, ""],
    ["Exact type signatures", SUMMARY.with_signatures || 0,
      "searchable Lean signatures", "has:sig"],
    ["Guarded axiom footprints", SUMMARY.axiom_guarded || 0,
      `${int(SUMMARY.axiom_free || 0)} axiom-free · ${int(SUMMARY.choice_free || 0)} choice-free`, "axiom:guarded"],
    ["Official test vectors", SUMMARY.with_vectors || 0,
      "linked to KAT / adversarial suites", "has:vectors"],
    ["Non-vacuity & tightness", SUMMARY.with_witnesses != null ? SUMMARY.with_witnesses : (SUMMARY.with_nonvacuity || 0),
      `${int(SUMMARY.with_nonvacuity || 0)} non-vacuity · ${int(SUMMARY.with_counterexamples || 0)} counterexamples`, "has:witnesses"],
  ];
  kpisEl.innerHTML = kpiSpecs.map(([label, val, note, token]) =>
    `<button type="button" class="card tile tile-link" data-kpi-token="${esc(token)}" style="text-align:left;cursor:pointer">` +
    `<div class="label"><span>${esc(label)}</span>${token ? '<span class="tile-go" aria-hidden="true">→</span>' : ""}</div>` +
    `<div class="value num">${int(val)}</div>` +
    `<div class="note">${esc(note)}</div></button>`
  ).join("");

  const state = {
    q: "",
    sort: "relevance",
    page: 0,
    sel: null,
    matched: [],
  };

  /** Parse structured query tokens (`area:`, `axiom:`, `has:`, `review:`, `model:"Word RAM"`, `kind:`, `mod:`) + free terms. */
  function parseQuery(raw) {
    const filters = {
      areas: [],
      axioms: [],
      has: [],
      reviews: [],
      models: [],
      kinds: [],
      mods: [],
    };
    const terms = [];
    const tokens = (raw || "").trim().match(/[A-Za-z]+:"[^"]+"|"[^"]+"|\S+/g) || [];
    for (const tok of tokens) {
      const colon = tok.indexOf(":");
      if (colon > 0 && !tok.startsWith('"')) {
        const k = tok.slice(0, colon).toLowerCase();
        const v = tok.slice(colon + 1).replace(/^"|"$/g, "").toLowerCase();
        if (!v) continue;
        if (k === "area") { filters.areas.push(v); continue; }
        if (k === "axiom" || k === "axioms") { filters.axioms.push(v); continue; }
        if (k === "has") { filters.has.push(v); continue; }
        if (k === "review") { filters.reviews.push(v); continue; }
        if (k === "model") { filters.models.push(v); continue; }
        if (k === "kind") { filters.kinds.push(v); continue; }
        if (k === "mod" || k === "module") { filters.mods.push(v); continue; }
      }
      const clean = tok.replace(/^"|"$/g, "").toLowerCase();
      if (clean) terms.push(clean);
    }
    return { filters, terms };
  }

  function matchAxiomFilter(rec, val) {
    const ax = rec.e.axiom || {};
    const isStd = ax.mode === "audit_ceiling" || (ax.guarded && ax.standard !== false && rec.axiomsL.every((a) => ["propext", "classical.choice", "quot.sound"].includes(a)));
    if (val === "none" || val === "axiom-free" || val === "free" || val === "empty") {
      return Boolean(ax.guarded && ax.axiom_free);
    }
    if (val === "choice-free" || val === "constructive") {
      return Boolean(ax.guarded && isStd && ax.choice_free);
    }
    if (val === "guarded") return Boolean(ax.guarded);
    if (val === "standard") return Boolean(isStd);
    if (val === "non-standard" || val === "nonstandard") return Boolean(ax.guarded && !isStd);
    if (val === "sorry") return ax.mode === "cone_sorry";
    if (val === "propext") return Boolean(ax.guarded && rec.axiomsL.includes("propext"));
    if (val === "choice" || val === "classical.choice") return Boolean(ax.guarded && rec.axiomsL.includes("classical.choice"));
    if (val === "quot" || val === "quot.sound") return Boolean(ax.guarded && rec.axiomsL.includes("quot.sound"));
    return rec.axiomsL.some((a) => a.includes(val));
  }

  function matchHasFilter(rec, val) {
    if (val === "vectors" || val === "vector" || val === "kat") return Boolean(rec.e.vectors && rec.e.vectors.length);
    if (val === "nonvacuity" || val === "non-vacuity") return Boolean(rec.e.nonvacuity && rec.e.nonvacuity.length);
    if (val === "counterexample" || val === "counterexamples" || val === "tightness") {
      return Boolean(rec.e.counterexamples && rec.e.counterexamples.length);
    }
    if (val === "witnesses" || val === "witness") {
      return Boolean((rec.e.nonvacuity && rec.e.nonvacuity.length) || (rec.e.counterexamples && rec.e.counterexamples.length));
    }
    if (val === "sources" || val === "source" || val === "citation") return Boolean(rec.e.sources && rec.e.sources.length);
    if (val === "sig" || val === "signature") return Boolean(rec.e.sig);
    return false;
  }

  function scoreRecord(rec, parsed) {
    const f = parsed.filters;
    if (f.areas.length && !f.areas.some((a) => rec.areaL === a || rec.areaL.startsWith(a))) return -1;
    if (f.axioms.length && !f.axioms.every((a) => matchAxiomFilter(rec, a))) return -1;
    if (f.has.length && !f.has.every((h) => matchHasFilter(rec, h))) return -1;
    if (f.reviews.length && !f.reviews.some((r) => rec.reviewL.startsWith(r))) return -1;
    if (f.models.length && !f.models.some((m) => rec.modelL.includes(m))) return -1;
    if (f.kinds.length && !f.kinds.some((k) => rec.kindL === k)) return -1;
    if (f.mods.length && !f.mods.every((m) => rec.modL.includes(m))) return -1;

    let score = rec.e.result_id ? 10 : 2;
    for (const term of parsed.terms) {
      let best = 0;
      if (rec.tailL === term || rec.nameL === term) best = 100;
      else if (rec.tailL.startsWith(term) || rec.nameL.includes(term)) best = 65;
      else if (rec.titleL.includes(term)) best = 50;
      else if (rec.sigL.includes(term)) best = 42;
      else if (rec.modL.includes(term)) best = 30;
      else if (rec.topicL.includes(term) || rec.srcL.includes(term)) best = 20;
      else if (rec.docL.includes(term)) best = 12;
      else return -1;
      score += best;
    }
    if (!parsed.terms.length) score += rec.trustScore;
    return score;
  }

  function syncChips() {
    const tokens = new Set((state.q.trim().split(/\s+/) || []).map((t) => t.toLowerCase()));
    chipBtns.forEach((btn) => {
      const tok = (btn.dataset.token || "").toLowerCase();
      btn.setAttribute("aria-pressed", String(tokens.has(tok)));
    });
    clearBtn.hidden = !state.q.trim();
  }

  function pushHash() {
    V.setHash({
      q: state.q.trim(),
      sort: state.sort !== "relevance" ? state.sort : "",
      sel: state.sel != null && ENTRIES[state.sel] ? ENTRIES[state.sel].id : "",
    });
  }

  function selectEntry(entryIdx, updateUrl) {
    if (entryIdx == null || !ENTRIES[entryIdx]) {
      detailEl.innerHTML = `<p class="empty">No matching theorem selected.</p>`;
      return;
    }
    state.sel = entryIdx;
    window.CsfTrustCard.mount(detailEl, ENTRIES[entryIdx], { bib: S.bib, reviews: S.reviews });
    resultsEl.querySelectorAll(".search-hit").forEach((btn) => {
      const isSel = Number(btn.dataset.idx) === entryIdx;
      btn.setAttribute("aria-selected", String(isSel));
      if (isSel && updateUrl && typeof btn.scrollIntoView === "function") {
        btn.scrollIntoView({ block: "nearest" });
      }
    });
    if (updateUrl) pushHash();
  }

  function renderList(updateUrl, syncPageToSel = false) {
    const parsed = parseQuery(state.q);
    const hits = [];
    for (const rec of INDEX) {
      const sc = scoreRecord(rec, parsed);
      if (sc >= 0) hits.push({ rec, sc });
    }
    if (state.sort === "name") {
      hits.sort((a, b) => a.rec.nameL.localeCompare(b.rec.nameL));
    } else if (state.sort === "trust") {
      hits.sort((a, b) => (b.rec.trustScore - a.rec.trustScore) || (b.sc - a.sc) || a.rec.nameL.localeCompare(b.rec.nameL));
    } else if (state.sort === "area") {
      hits.sort((a, b) => a.rec.areaL.localeCompare(b.rec.areaL) || (b.sc - a.sc));
    } else {
      hits.sort((a, b) => (b.sc - a.sc) || (b.rec.trustScore - a.rec.trustScore) || a.rec.nameL.localeCompare(b.rec.nameL));
    }

    state.matched = hits;
    const totalPages = Math.max(1, Math.ceil(hits.length / PAGE_SIZE));
    if (syncPageToSel && state.sel != null) {
      const selPos = hits.findIndex((h) => h.rec.idx === state.sel);
      if (selPos >= 0) {
        state.page = Math.floor(selPos / PAGE_SIZE);
      }
    }
    if (state.page >= totalPages) state.page = 0;

    statsEl.textContent = `${int(hits.length)} matching ${hits.length === 1 ? "theorem" : "theorems"} out of ${int(ENTRIES.length)}`;
    syncChips();

    if (!hits.length) {
      resultsEl.innerHTML = `<p class="empty" style="padding:18px">No theorems match <code>${esc(state.q)}</code>. Try removing a filter or searching by module/type token.</p>`;
      pagerEl.innerHTML = "";
      detailEl.innerHTML = `<p class="empty">Adjust your search query to inspect Kernel-Trust Cards.</p>`;
      if (updateUrl) pushHash();
      return;
    }

    const start = state.page * PAGE_SIZE;
    const slice = hits.slice(start, start + PAGE_SIZE);
    resultsEl.innerHTML = slice.map(({ rec }) => {
      const e = rec.e;
      const selected = state.sel === rec.idx;
      const sigPreview = e.sig ? `<div class="search-hit-sig">${esc(e.sig.length > 180 ? e.sig.slice(0, 179) + "…" : e.sig)}</div>` : "";
      const titleLine = e.title && e.title !== e.name ? `<div class="search-hit-title">${esc(e.title)}</div>` : "";
      return `<button type="button" class="search-hit" role="option" data-idx="${rec.idx}" aria-selected="${selected}">` +
        `<div class="search-hit-top"><span class="search-hit-name mono">${esc(e.name)}</span>` +
        `<span class="small muted">${esc(e.module || "")}</span></div>` +
        titleLine + sigPreview +
        `<div class="search-hit-badges">${window.CsfTrustCard.renderCompactPills(e, { reviews: S.reviews })}</div>` +
        `</button>`;
    }).join("");

    resultsEl.querySelectorAll(".search-hit").forEach((btn) => {
      btn.onclick = () => {
        selectEntry(Number(btn.dataset.idx), true);
        if (window.innerWidth <= 960) detailEl.scrollIntoView({ behavior: "smooth", block: "start" });
      };
    });

    pagerEl.innerHTML = totalPages > 1
      ? `<button type="button" class="search-btn" id="pg-prev"${state.page === 0 ? " disabled" : ""}>← Prev</button>` +
        `<span class="small num">Page ${state.page + 1} of ${totalPages}</span>` +
        `<button type="button" class="search-btn" id="pg-next"${state.page + 1 >= totalPages ? " disabled" : ""}>Next →</button>`
      : `<span class="small muted">Showing all ${int(hits.length)} results</span>`;

    const prevBtn = document.getElementById("pg-prev");
    const nextBtn = document.getElementById("pg-next");
    if (prevBtn) prevBtn.onclick = () => { state.page = Math.max(0, state.page - 1); renderList(false); resultsEl.scrollTop = 0; };
    if (nextBtn) nextBtn.onclick = () => { state.page = Math.min(totalPages - 1, state.page + 1); renderList(false); resultsEl.scrollTop = 0; };

    // Ensure selected entry is visible or default to the top hit.
    if (state.sel == null || !hits.some((h) => h.rec.idx === state.sel)) {
      selectEntry(slice[0].rec.idx, false);
    } else {
      selectEntry(state.sel, false);
    }
    if (updateUrl) pushHash();
  }

  function toggleFilterToken(token) {
    const parts = state.q.trim() ? state.q.trim().split(/\s+/) : [];
    const low = token.toLowerCase();
    const idx = parts.findIndex((p) => p.toLowerCase() === low);
    if (idx >= 0) parts.splice(idx, 1);
    else parts.push(token);
    state.q = parts.join(" ");
    qInput.value = state.q;
    state.page = 0;
    renderList(true);
  }

  let debounceTimer = null;
  qInput.addEventListener("input", () => {
    state.q = qInput.value;
    state.page = 0;
    clearTimeout(debounceTimer);
    debounceTimer = setTimeout(() => renderList(true), 60);
  });

  clearBtn.onclick = () => {
    state.q = "";
    qInput.value = "";
    state.page = 0;
    renderList(true);
    qInput.focus();
  };

  sortSel.onchange = () => {
    state.sort = sortSel.value;
    state.page = 0;
    renderList(true);
  };

  chipBtns.forEach((btn) => {
    btn.onclick = () => toggleFilterToken(btn.dataset.token || "");
  });

  kpisEl.querySelectorAll("[data-kpi-token]").forEach((btn) => {
    btn.onclick = () => {
      const tok = btn.getAttribute("data-kpi-token") || "";
      state.q = tok;
      qInput.value = tok;
      state.page = 0;
      renderList(true);
    };
  });

  document.addEventListener("keydown", (ev) => {
    if (ev.key === "/" && document.activeElement !== qInput && !ev.ctrlKey && !ev.metaKey && !ev.altKey) {
      ev.preventDefault();
      qInput.focus();
      qInput.select();
    } else if (ev.key === "Escape" && document.activeElement === qInput && state.q) {
      state.q = "";
      qInput.value = "";
      state.page = 0;
      renderList(true);
    } else if ((ev.key === "ArrowDown" || ev.key === "ArrowUp") && state.matched.length && document.activeElement !== sortSel) {
      const curPos = state.matched.findIndex((h) => h.rec.idx === state.sel);
      if (curPos >= 0) {
        const nextPos = ev.key === "ArrowDown"
          ? Math.min(state.matched.length - 1, curPos + 1)
          : Math.max(0, curPos - 1);
        if (nextPos !== curPos) {
          ev.preventDefault();
          const targetPage = Math.floor(nextPos / PAGE_SIZE);
          state.sel = state.matched[nextPos].rec.idx;
          if (targetPage !== state.page) {
            state.page = targetPage;
            renderList(true);
          } else {
            selectEntry(state.sel, true);
          }
        }
      }
    }
  });

  function applyHash() {
    const h = V.getHash();
    state.q = h.q || "";
    qInput.value = state.q;
    state.sort = h.sort && ["relevance", "name", "trust", "area"].includes(h.sort) ? h.sort : "relevance";
    sortSel.value = state.sort;
    state.sel = h.sel && BY_ID.has(h.sel) ? BY_ID.get(h.sel) : null;
    state.page = 0;
    renderList(false, true);
  }

  applyHash();
  window.addEventListener("hashchange", applyHash);
})();
