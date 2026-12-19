// Cryptographic Standards explorer: filter by standards body (IETF/IRTF-CFRG, NIST, C2SP),
// toggle assurance badges (Test Vectors, Security Proof, Asymptotic PPT, UC, QROM), search by
// RFC/FIPS/primitive/module/declaration/assumption, and inspect verified Lean statements & links.
"use strict";
(() => {
  const { data, meta, int, esc } = V;
  V.header("Standards");

  const SP = data.standards || {};
  const ITEMS = SP.standards || [];
  const BODIES = SP.bodies || [];
  const BADGE_DEFS = SP.badges || [];
  const ASSUMPTIONS = SP.assumptions || [];
  const REVIEW_GUIDES = SP.review_guides || {};
  const DEFAULT_GUIDE = SP.review_guide || [];
  const COUNTS = SP.counts || { total: ITEMS.length, by_body: {}, by_badge: {} };
  const FORMALIZED_BADGES = COUNTS.formalized_by_badge || COUNTS.by_badge || {};
  const FORMALIZED_COUNT = COUNTS.formalized != null
    ? COUNTS.formalized
    : ITEMS.filter((s) => !s.foundations_only).length;
  const FOUNDATIONS_COUNT = COUNTS.foundations_only != null
    ? COUNTS.foundations_only
    : ITEMS.length - FORMALIZED_COUNT;

  const byId = new Map(ITEMS.map((s, i) => [s.id, i]));
  const bodyByKey = new Map(BODIES.map((b) => [b.key, b]));
  const badgeMeta = new Map(BADGE_DEFS.map(([slug, label, icon, cls, desc]) => [
    label, { slug, label, icon, cls, desc },
  ]));
  const badgeBySlug = new Map(BADGE_DEFS.map(([slug, label]) => [slug, label]));

  const BODY_COLOR = {
    "ietf-cfrg": "var(--s1)",
    "nist": "var(--s3)",
    "c2sp": "var(--s7)",
  };
  const ASS_STYLE = {
    standard: ["tb-info", "std"],
    novel: ["tb-warn", "novel"],
    vocabulary: ["tb-muted", "vocab"],
  };

  function safeExternalUrl(url) {
    return /^https?:\/\//i.test(url || "") ? url : "";
  }

  function bodyDot(bodyKey) {
    const col = BODY_COLOR[bodyKey] || "var(--other)";
    return `<span class="key" style="background:${col}"></span>`;
  }

  function renderBadge(label, small = false) {
    const bm = badgeMeta.get(label) || { icon: "·", cls: "tb-muted", desc: "" };
    return `<span class="tbadge ${esc(bm.cls)}${small ? " tbadge-sm" : ""}"` +
      `${bm.desc ? ` data-tip="${esc(bm.desc)}"` : ""}>${esc(bm.icon)} ${esc(label)}</span>`;
  }

  // Precompute rich search haystack per standard.
  const haystacks = ITEMS.map((s) => {
    const declText = (s.decls || []).map((d) => `${d[0]} ${d[2] || ""}`).join(" ");
    const assText = (s.assumptions || []).map((ai) => {
      const a = ASSUMPTIONS[ai];
      return a ? `${a.name} ${a.full} ${a.status}` : "";
    }).join(" ");
    const resText = (s.results || []).map(([id, t]) => `${id} ${t}`).join(" ");
    return [
      s.spec_id, s.title, s.body, s.body_label, s.primitive, s.coverage,
      (s.modules || []).join(" "), declText, (s.tests || []).join(" "),
      s.tests_note, s.security, s.assumptions_text, assText, resText,
      (s.badges || []).join(" "),
    ].join(" ").toLowerCase();
  });

  // ---- Summary KPI tiles --------------------------------------------------------------------
  const tilesEl = document.getElementById("tiles");
  if (tilesEl) {
    const byBody = COUNTS.by_body || {};
    const tileSpecs = [
      {
        label: "Formalized standards",
        value: FORMALIZED_COUNT,
        note: FOUNDATIONS_COUNT
          ? `+ ${int(FOUNDATIONS_COUNT)} foundations-only · synced from results/standards-*.md`
          : `${BODIES.length} standards bodies synced from results/standards-*.md`,
        action: () => { state.body = ""; state.badge = ""; syncControls(); render(true); },
      },
      ...BODIES.map((b) => ({
        label: b.label,
        value: byBody[b.key] || b.count || 0,
        note: b.foundations_only && b.foundations_only === b.count
          ? `${b.path} (foundations only)`
          : b.path,
        dot: BODY_COLOR[b.key],
        action: () => { state.body = state.body === b.key ? "" : b.key; syncControls(); render(true); },
      })),
      {
        label: "With test vectors",
        value: FORMALIZED_BADGES["Test Vectors"] || 0,
        note: "official NIST / RFC / Round-3 KAT checks",
        action: () => { state.badge = state.badge === "Test Vectors" ? "" : "Test Vectors"; syncControls(); render(true); },
      },
      {
        label: "With security proofs",
        value: FORMALIZED_BADGES["Security Proof"] || 0,
        note: `${int(FORMALIZED_BADGES["Asymptotic PPT"] || 0)} asymptotic PPT · ${int(FORMALIZED_BADGES["UC"] || 0)} UC`,
        action: () => { state.badge = state.badge === "Security Proof" ? "" : "Security Proof"; syncControls(); render(true); },
      },
    ];
    tilesEl.innerHTML = tileSpecs.map((t, idx) =>
      `<button type="button" class="card tile tile-link std-tile" data-tile="${idx}">` +
      `<div class="label"><span>${t.dot ? `<span class="key" style="background:${t.dot}"></span>` : ""}${esc(t.label)}</span>` +
      `<span class="tile-go" aria-hidden="true">→</span></div>` +
      `<div class="value num">${int(t.value)}</div>` +
      `<div class="note">${esc(t.note)}</div></button>`
    ).join("");
    tilesEl.querySelectorAll("button[data-tile]").forEach((btn) => {
      btn.onclick = () => tileSpecs[+btn.dataset.tile].action();
    });
  }

  // ---- Controls & state ---------------------------------------------------------------------
  const state = { q: "", body: "", badge: "", sort: "catalog", sel: null };
  const qEl = document.getElementById("q");
  const sortEl = document.getElementById("sort");
  const bodiesEl = document.getElementById("bodies");
  const badgesEl = document.getElementById("badges");
  const countEl = document.getElementById("count");
  const listEl = document.getElementById("list");
  const detailEl = document.getElementById("detail");
  const guideEl = document.getElementById("review-guide");

  const sortOpts = [
    ["catalog", "Catalog order"],
    ["spec", "Standard ID (A–Z)"],
    ["badges", "Most assurance badges"],
    ["modules", "Most Lean modules"],
    ["results", "Most registered results"],
  ];
  sortEl.innerHTML = sortOpts.map(([v, l]) => `<option value="${v}">${esc(l)}</option>`).join("");

  if (bodiesEl) {
    const allChip = `<button type="button" class="chip" data-body="" aria-pressed="true">` +
      `All bodies <span class="muted num" style="margin-left:4px">${int(ITEMS.length)}</span></button>`;
    const bodyChips = BODIES.map((b) =>
      `<button type="button" class="chip" data-body="${esc(b.key)}" aria-pressed="false" data-tip="${esc(b.description || "")}">` +
      `${bodyDot(b.key)}${esc(b.label)} <span class="muted num" style="margin-left:4px">${int(b.count || 0)}</span></button>`
    ).join("");
    bodiesEl.innerHTML = allChip + bodyChips;
    bodiesEl.querySelectorAll("button[data-body]").forEach((btn) => {
      btn.onclick = () => {
        const key = btn.dataset.body;
        state.body = state.body === key ? "" : key;
        syncControls();
        render(true);
      };
    });
  }

  if (badgesEl) {
    const byBadge = COUNTS.by_badge || {};
    const active = BADGE_DEFS.filter(([, label]) => (byBadge[label] || 0) > 0);
    badgesEl.innerHTML = active.map(([slug, label, icon, , desc]) =>
      `<button type="button" class="chip" data-badge="${esc(label)}" data-slug="${esc(slug)}" aria-pressed="false" data-tip="${esc(desc)}">` +
      `${esc(icon)} ${esc(label)} <span class="muted num" style="margin-left:4px">${int(byBadge[label] || 0)}</span></button>`
    ).join("");
    badgesEl.querySelectorAll("button[data-badge]").forEach((btn) => {
      btn.onclick = () => {
        const lbl = btn.dataset.badge;
        state.badge = state.badge === lbl ? "" : lbl;
        syncControls();
        render(true);
      };
    });
  }

  function syncControls() {
    if (bodiesEl) {
      bodiesEl.querySelectorAll("button[data-body]").forEach((btn) => {
        btn.setAttribute("aria-pressed", String(btn.dataset.body === state.body));
      });
    }
    if (badgesEl) {
      badgesEl.querySelectorAll("button[data-badge]").forEach((btn) => {
        btn.setAttribute("aria-pressed", String(btn.dataset.badge === state.badge));
      });
    }
    sortEl.value = state.sort;
  }

  function pushHash() {
    const bMeta = state.badge ? badgeMeta.get(state.badge) : null;
    V.setHash({
      s: state.sel != null && ITEMS[state.sel] ? ITEMS[state.sel].id : "",
      body: state.body,
      badge: bMeta ? bMeta.slug : state.badge,
      q: state.q,
      sort: state.sort === "catalog" ? "" : state.sort,
    });
  }

  qEl.oninput = () => { state.q = qEl.value.trim().toLowerCase(); render(true); };
  sortEl.onchange = () => { state.sort = sortEl.value; render(true); };

  function matches(i) {
    const s = ITEMS[i];
    if (state.body && s.body !== state.body) return false;
    if (state.badge && !(s.badges || []).includes(state.badge)) return false;
    if (!state.q) return true;
    const hay = haystacks[i];
    return state.q.split(/\s+/).every((tok) => hay.includes(tok));
  }

  function render(updateUrl = false) {
    const idx = [];
    for (let i = 0; i < ITEMS.length; i++) if (matches(i)) idx.push(i);
    const cmp = {
      catalog: (a, b) => a - b,
      spec: (a, b) => ITEMS[a].spec_id.localeCompare(ITEMS[b].spec_id) || a - b,
      badges: (a, b) => (ITEMS[b].badges || []).length - (ITEMS[a].badges || []).length || a - b,
      modules: (a, b) => (ITEMS[b].modules || []).length - (ITEMS[a].modules || []).length || a - b,
      results: (a, b) => (ITEMS[b].results || []).length - (ITEMS[a].results || []).length || a - b,
    }[state.sort] || ((a, b) => a - b);
    idx.sort(cmp);

    const hasFilter = Boolean(state.q || state.body || state.badge);
    const resetBtn = hasFilter
      ? ` · <button type="button" class="bk-clear-btn" id="reset-filters">Reset filters</button>`
      : "";
    countEl.innerHTML = `${int(idx.length)} of ${int(ITEMS.length)} standards` + resetBtn;
    const rb = document.getElementById("reset-filters");
    if (rb) {
      rb.onclick = () => {
        state.q = ""; qEl.value = "";
        state.body = "";
        state.badge = "";
        syncControls();
        render(true);
      };
    }

    if (!idx.length) {
      listEl.innerHTML = `<p class="empty" style="padding:14px">No standards match the current filters.</p>`;
    } else {
      const activeBodyMeta = state.body ? bodyByKey.get(state.body) : null;
      const bodyBanner = activeBodyMeta && activeBodyMeta.note
        ? `<div class="std-note" role="note">${esc(activeBodyMeta.note)}</div>`
        : "";
      listEl.innerHTML = bodyBanner +
        `<table><thead><tr><th scope="col">Standard &amp; primitive</th><th scope="col" class="r">Modules</th></tr></thead><tbody>` +
        idx.map((i) => {
          const s = ITEMS[i];
          const allBadges = s.badges || [];
          const overflow = allBadges.length > 5
            ? `<span class="tbadge tb-muted tbadge-sm" data-tip="${esc(allBadges.slice(5).join(", "))}">+${int(allBadges.length - 5)}</span>`
            : "";
          const bHtml = allBadges.slice(0, 5).map((b) => renderBadge(b, true)).join("") + overflow;
          const bodyInfo = bodyByKey.get(s.body);
          const bodyShort = bodyInfo ? (bodyInfo.short_label || bodyInfo.label) : s.body_label;
          return `<tr data-i="${i}" aria-selected="${state.sel === i}">` +
            `<td><div><b>${esc(s.spec_id)}</b> · <span class="small">${esc(s.primitive)}</span></div>` +
            `<div class="small muted" style="margin-top:1px">${esc(s.title)}</div>` +
            `<div class="res-row-badges"><span class="tag">${bodyDot(s.body)}${esc(bodyShort)}</span>${bHtml}</div></td>` +
            `<td class="r num">${int((s.modules || []).length)}</td></tr>`;
        }).join("") + `</tbody></table>`;
      listEl.querySelectorAll("tbody tr").forEach((tr) => {
        tr.onclick = () => select(+tr.dataset.i, true);
      });
    }
    renderReviewGuide();
    if (updateUrl) pushHash();
  }

  function select(i, updateUrl = true) {
    state.sel = i;
    const s = ITEMS[i];
    if (!s) return;

    let html = `<div class="tag">${bodyDot(s.body)}${esc(s.body_label)} · ${esc(s.primitive)}</div>`;
    html += `<h2 style="margin:4px 0 6px">${esc(s.spec_id)}</h2>`;
    html += `<p class="small" style="margin:0 0 8px;max-width:78ch">${esc(s.title)}</p>`;
    if (s.coverage) {
      html += `<p class="small muted" style="margin:0 0 8px">Coverage: ${esc(s.coverage)}</p>`;
    }

    if (s.foundations_only) {
      const bMeta = bodyByKey.get(s.body);
      const noteMsg = (bMeta && bMeta.note)
        ? bMeta.note
        : "Foundations only: verified component primitives on main; standalone specification layer remains open.";
      html += `<div class="std-note" role="note"><b>Foundations only:</b> ${esc(noteMsg)}</div>`;
    }

    // 1. Assurance badges
    if (s.badges && s.badges.length) {
      html += `<div class="trust-row">${s.badges.map((b) => renderBadge(b)).join("")}</div>`;
    }

    // 2. Primary links: catalog line + external spec URLs
    const links = [
      `<a href="${esc(V.source(s.source_path, s.line || undefined))}">Catalog: <code>${esc(s.source_path.replace(/^results\//, ""))}#L${int(s.line)}</code></a>`,
    ];
    (s.spec_urls || []).forEach((u, ui) => {
      const safe = safeExternalUrl(u);
      if (safe) {
        const lbl = (s.spec_urls.length > 1) ? `Spec ${ui + 1} ↗` : "Specification ↗";
        links.push(`<a href="${esc(safe)}" target="_blank" rel="noopener">${lbl}</a>`);
      }
    });
    html += `<div class="links">${links.join("")}</div>`;

    // 3. Security Game & Reduction Theorem
    if (s.security) {
      html += `<div class="section-title">Security game &amp; reduction theorem</div>` +
        `<div class="stmt-card"><p class="small" style="margin:0;max-width:78ch">${esc(s.security)}</p></div>`;
    }

    // 4. Hardness Assumptions (cross-linked to assumptions.md)
    html += `<div class="section-title">Hardness assumptions</div>`;
    if (s.assumptions && s.assumptions.length) {
      html += `<ul class="cite-list">` + s.assumptions.map((ai) => {
        const a = ASSUMPTIONS[ai];
        if (!a) return "";
        const [cls] = ASS_STYLE[a.status] || ["tb-muted"];
        const invHref = V.source(a.file || "manual/programs-crypto-and-probability/assumptions.md", a.line || undefined);
        const assLinks = [`<a href="${esc(invHref)}">assumptions.md${a.line ? `#L${int(a.line)}` : ""}</a>`];
        if (a.nonvacuity_file) {
          const nvLbl = a.nonvacuity_decl
            ? `Non-vacuity: ${a.nonvacuity_decl}`
            : `Non-vacuity: ${a.nonvacuity_file.split("/").pop()}`;
          assLinks.push(`<a href="${esc(V.source(a.nonvacuity_file))}">${esc(nvLbl)}</a>`);
        }
        return `<li class="cite-item">` +
          `<div><code><b>${esc(a.name)}</b></code> <span class="tbadge ${cls} tbadge-sm">${esc(a.status)}</span></div>` +
          (a.source ? `<div class="small" style="margin-top:3px">${esc(a.source)}</div>` : "") +
          `<div class="cite-links">${assLinks.join("")}</div></li>`;
      }).join("") + `</ul>`;
      if (s.assumptions_text) {
        html += `<p class="small muted" style="margin:6px 0 0">${esc(s.assumptions_text)}</p>`;
      }
    } else {
      html += `<p class="small" style="margin:0">${esc(s.assumptions_text || "None")}</p>`;
    }

    // 5. Key Lean Declarations
    if (s.decls && s.decls.length) {
      html += `<div class="section-title">Key Lean declarations (${int(s.decls.length)})</div>` +
        `<div class="decl-list">` + s.decls.map(([raw, mod, full, line]) => {
          const modRel = mod ? mod.replace(/\./g, "/") + ".lean" : "";
          const apiLink = mod
            ? `<a href="${esc(V.apiDecl(mod, full))}"><code>${esc(raw)}</code></a>`
            : `<code>${esc(raw)}</code>`;
          const srcLink = modRel
            ? `<a class="src-ln" href="${esc(V.source(modRel, line || undefined))}">${line ? `#L${int(line)}` : "source"}</a>`
            : "";
          return `<div class="decl-row"><span class="grow">${apiLink}</span>${srcLink}</div>`;
        }).join("") + `</div>`;
    }

    // 6. Formalized Lean Modules
    if (s.modules && s.modules.length) {
      html += `<div class="section-title">Formalized Lean modules (${int(s.modules.length)})</div>` +
        `<div class="decl-list">` + s.modules.map((m) =>
          `<div class="decl-row"><span class="grow"><a href="modules.html#m=${encodeURIComponent(m)}"><code>${esc(m)}</code></a></span>` +
          `<span class="stmt-actions"><a href="${esc(V.apiModule(m))}">API</a><a href="atlas.html#m=${encodeURIComponent(m)}">Atlas</a></span></div>`
        ).join("") + `</div>`;
    }

    // 7. Test Vectors & Witnesses
    html += `<div class="section-title">Test vectors &amp; witnesses (${int((s.tests || []).length)})</div>`;
    if (s.tests && s.tests.length) {
      html += `<div class="namelist" style="margin-bottom:6px">` + s.tests.map((tp) => {
        const shortT = tp.replace(/^CslibFrontierTests\//, "");
        return `<a href="${esc(V.source(tp))}"><code>${esc(shortT)}</code></a>`;
      }).join("") + `</div>`;
    }
    if (s.tests_note) {
      html += `<p class="small muted" style="margin:0;max-width:78ch">${esc(s.tests_note)}</p>`;
    }

    // 8. Linked Registered Results
    if (s.results && s.results.length) {
      html += `<div class="section-title">Linked registered results (${int(s.results.length)})</div>` +
        `<ul style="margin:0;padding-left:18px">` +
        s.results.map(([rid, title]) =>
          `<li class="small"><a href="results.html#r=${encodeURIComponent(rid)}"><b>${esc(title)}</b></a> <code class="muted">${esc(rid)}</code></li>`
        ).join("") + `</ul>`;
    }

    detailEl.innerHTML = html;
    listEl.querySelectorAll("tbody tr").forEach((tr) => tr.setAttribute("aria-selected", String(+tr.dataset.i === i)));
    if (updateUrl) pushHash();
    if (window.innerWidth <= 900) detailEl.scrollIntoView({ behavior: "smooth", block: "start" });
  }

  // ---- Collapsible Spec-Author Review Guide (per-body, switches with filter) ----------------
  function renderReviewGuide() {
    if (!guideEl) return;
    const guideEntries = Object.entries(REVIEW_GUIDES).filter(([, steps]) => steps && steps.length);
    if (!guideEntries.length && !DEFAULT_GUIDE.length) {
      guideEl.innerHTML = "";
      return;
    }
    const wasOpen = Boolean(guideEl.querySelector("details[open]"));
    const openAttr = wasOpen ? " open" : "";
    if (state.body && REVIEW_GUIDES[state.body] && REVIEW_GUIDES[state.body].length) {
      const bMeta = bodyByKey.get(state.body);
      const bLbl = bMeta ? bMeta.label : state.body;
      const steps = REVIEW_GUIDES[state.body];
      guideEl.innerHTML =
        `<details class="card std-guide"${openAttr}>` +
        `<summary><b>Spec-Author Review Guide — ${esc(bLbl)}</b> (${int(steps.length)} steps)</summary>` +
        `<ol class="std-guide-list">` +
        steps.map((step) => `<li><b>${esc(step.title)}:</b> ${esc(step.detail)}</li>`).join("") +
        `</ol></details>`;
      return;
    }
    if (guideEntries.length > 1) {
      const sections = guideEntries.map(([bKey, steps]) => {
        const bMeta = bodyByKey.get(bKey);
        const bLbl = bMeta ? bMeta.label : bKey;
        return `<div class="std-guide-body"><h4>${bodyDot(bKey)}${esc(bLbl)}</h4>` +
          `<ol class="std-guide-list">` +
          steps.map((step) => `<li><b>${esc(step.title)}:</b> ${esc(step.detail)}</li>`).join("") +
          `</ol></div>`;
      }).join("");
      guideEl.innerHTML =
        `<details class="card std-guide"${openAttr}>` +
        `<summary><b>Spec-Author Review Guides</b> — how to audit formalized standards across all ${int(guideEntries.length)} bodies</summary>` +
        sections + `</details>`;
      return;
    }
    const steps = guideEntries.length ? guideEntries[0][1] : DEFAULT_GUIDE;
    guideEl.innerHTML =
      `<details class="card std-guide"${openAttr}>` +
      `<summary><b>Spec-Author Review Guide</b> — how to audit a formalized cryptographic standard in cslib-frontier (${int(steps.length)} steps)</summary>` +
      `<ol class="std-guide-list">` +
      steps.map((step) => `<li><b>${esc(step.title)}:</b> ${esc(step.detail)}</li>`).join("") +
      `</ol></details>`;
  }

  // ---- URL hash deep-linking ----------------------------------------------------------------
  function applyHash(initial = false) {
    const h = V.getHash();
    state.q = (h.q || "").trim().toLowerCase();
    qEl.value = h.q || "";
    state.body = h.body && bodyByKey.has(h.body) ? h.body : "";
    const rawBadge = h.badge || "";
    state.badge = badgeBySlug.get(rawBadge) || (badgeMeta.has(rawBadge) ? rawBadge : "");
    state.sort = h.sort && sortOpts.some(([v]) => v === h.sort) ? h.sort : "catalog";
    syncControls();
    if (h.s && byId.has(h.s)) {
      const idx = byId.get(h.s);
      render(false);
      if (initial || idx !== state.sel) select(idx, false);
    } else if (initial) {
      render(false);
      if (!ITEMS.length) {
        detailEl.innerHTML = `<p class="empty">No standards catalogs (<code>results/standards-*.md</code>) were present in this build.</p>`;
      } else {
        const firstRow = listEl.querySelector("tbody tr[data-i]");
        if (firstRow) select(+firstRow.dataset.i, false);
      }
    } else {
      state.sel = null;
      render(false);
      const firstRow = listEl.querySelector("tbody tr[data-i]");
      detailEl.innerHTML = firstRow
        ? `<p class="empty">Select a standard from the list to inspect its Lean modules, declarations, test vectors, and hardness assumptions.</p>`
        : `<p class="empty">No standards match the current filters.</p>`;
    }
  }

  applyHash(true);
  window.addEventListener("hashchange", () => applyHash(false));
})();
