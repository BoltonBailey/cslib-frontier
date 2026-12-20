// Observatory briefing: clickable headline tiles, exact Tokei breakdown, change digest,
// growth by area across all 12 top-level areas, and the static chart gallery.
"use strict";
(() => {
  const { data, meta, int, human, signed, date, esc, key, sparkline } = V;
  V.header("Briefing");
  const D = data.daily, rows = D.rows, dates = D.dates, last = rows.length - 1;
  const tokei = data.tokei || null;

  // ---- headline tiles (every tile links onward) ------------------------------------------------
  const R = data.rolling;
  const H = data.headline || {};
  const tiles = [
    ["Lines of Lean", (r) => r.lean_lines,
      tokei ? "exact Tokei breakdown below" : "repository, tests included",
      human, tokei ? tokei.totals.lines : null, tokei ? "#tokei" : "modules.html#sort=code"],
    ["Library code", (r) => r.lib_code, "lines, not comments or blank", human, null, "areas.html"],
    ["Library modules", (r) => r.modules, "explore modules or atlas", int, null, "modules.html"],
    ["Theorems", (r) => r.theorems,
      data.lean ? "value from the Lean census; changes and trend from source text" : "source text",
      human, H.theorems, "modules.html#sort=theorems"],
    ["Definitions", (r) => r.definitions,
      data.lean ? "value from the Lean census; changes and trend from source text" : "source text",
      human, H.definitions, "modules.html#sort=code"],
    ["Longest import chain", (r) => r.chain, "modules; bounds build time", int, null, "modules.html#sort=depth"],
  ];

  const tileRoot = document.getElementById("tiles");
  function tile(label, series, note, fmt, value, d1, d7, deltaText, href) {
    const el = document.createElement(href ? "a" : "div");
    el.className = href ? "card tile tile-link" : "card tile";
    if (href) el.href = href;
    const go = href ? `<span class="tile-go" aria-hidden="true">→</span>` : "";
    el.innerHTML =
      `<div class="label"><span>${esc(label)}</span>${go}</div>` +
      `<div class="value num">${fmt(value)}</div>` +
      `<div class="delta num">${deltaText || `<b>${signed(d1, fmt)}</b> 24 h · <b>${signed(d7, fmt)}</b> 7 days`}</div>` +
      (series && series.length >= 2 ? `<svg aria-hidden="true"></svg>` : "") +
      (note ? `<div class="note">${esc(note)}</div>` : "");
    tileRoot.appendChild(el);
    const svg = el.querySelector("svg");
    if (svg) sparkline(svg, dates, series, fmt);
  }

  tiles.forEach(([label, f, note, fmt, value, href]) => {
    const now = f(R["0"]);
    tile(label, rows.map(f), note, fmt, value != null ? value : now,
      now - f(R["1"]), now - f(R["7"]), null, href);
  });

  if (H.results != null && H.results > 0) {
    tile("Registered results", null,
      H.registry_source === "elaborated"
        ? "CslibFrontierResults · statements, citations & DAG"
        : "scanned from CslibFrontierResults · statements & citations",
      int, H.results, 0, 0, "explore statements &amp; trust badges", "results.html");
  }

  if (H.standards != null && H.standards > 0) {
    const tv = H.standards_test_vectors || 0;
    const sp = H.standards_security_proofs || 0;
    const fo = H.standards_foundations || 0;
    const sub = `<b>${int(tv)}</b> test vectors · <b>${int(sp)}</b> security proofs` +
      (fo ? ` · <b>${int(fo)}</b> foundations-only` : "");
    tile("Crypto standards", null,
      "IETF/CFRG, NIST & C2SP catalogs synced from results/",
      int, H.standards, 0, 0, sub, "standards.html");
  }

  if (H.quality_proof_lines != null) {
    const campSaved = H.quality_campaign_saved;
    const refSaved = H.quality_refactor_saved;
    const sub = `<b>${Number(H.quality_grind_pct || 0).toFixed(1)}%</b> grind · ` +
      `<b>${int(H.quality_monoliths_1500 || 0)}</b> ≥1.5K` +
      (campSaved != null ? ` · <b>${signed(-campSaved, human)}</b> #18835` : "") +
      (refSaved != null ? ` · <b>${signed(-refSaved, human)}</b> refactors` : "");
    tile("Quality observatory", null,
      `proof lines (median ${H.quality_proof_median ?? 0}, p95 ${H.quality_proof_p95 ?? 0}) · 6 health metrics`,
      human, H.quality_proof_lines, 0, 0, sub, "quality.html");
  }

  tile("Commits, last 24 hours", rows.map((r) => r.commits), "touching Lean files; trend per UTC day",
    int, R.commits["1"], 0, 0, `<b>${int(R.commits["7"])}</b> in 7 days`,
    meta.prs ? "prs.html" : "#what-changed");

  if (H.arch_area_pairs != null) {
    const leaks = H.arch_upward_leaks || 0;
    const crit = H.arch_critical_hubs || 0;
    const mono = H.arch_monoliths_gt_2000 || 0;
    tile("Architecture bridges", null,
      "layered area graph, Foundations upward leaks, hubs & monolith burn-down",
      int, H.arch_area_pairs, 0, 0,
      `<b>${int(leaks)}</b> upward leaks · <b>${int(crit)}</b> ≥1K hubs · <b>${int(mono)}</b> &gt;2K monoliths`,
      "architecture.html");
  }

  const auditBooks = data.audit_books || Object.keys(data.audit_daily).map((k) => ({
    key: k,
    short_title: k,
    summary: { formalizable: data.audit_totals[k] || 0, total: data.audit_totals[k] || 0, not_reusable: 0 },
  }));
  if (auditBooks.length > 3) {
    const combined = dates.map((_, i) => auditBooks.reduce((s, b) => s + ((data.audit_daily[b.key] || [])[i] || 0), 0));
    const hasSummaryCovered = auditBooks.every((b) => b.summary && typeof b.summary.covered === "number");
    const now = hasSummaryCovered
      ? auditBooks.reduce((s, b) => s + b.summary.covered, 0)
      : (combined[last] || 0);
    const at1 = auditBooks.reduce((s, b) => s + (data.audit_at[`${b.key}@1`] || 0), 0);
    const at7 = auditBooks.reduce((s, b) => s + (data.audit_at[`${b.key}@7`] || 0), 0);
    const form = auditBooks.reduce((s, b) => s + (b.summary ? b.summary.formalizable : 0), 0);
    const nr = auditBooks.reduce((s, b) => s + (b.summary ? b.summary.not_reusable : 0), 0);
    const pct = form > 0 ? ` (${(100 * now / form).toFixed(1)}%)` : "";
    tile("Textbook items covered", combined,
      `of ${int(form)} formalizable${pct} across ${auditBooks.length} books · ${int(nr)} not reusable`,
      int, now, now - at1, now - at7, null, "textbooks.html");
  } else {
    auditBooks.forEach((b) => {
      const series = data.audit_daily[b.key] || [];
      const sm = b.summary;
      const now = sm && typeof sm.covered === "number" ? sm.covered : (series[last] || 0);
      const note = sm && sm.formalizable > 0
        ? `of ${int(sm.formalizable)} formalizable (${sm.covered_of_formalizable_pct != null ? sm.covered_of_formalizable_pct.toFixed(1) + "%" : "—"})${sm.not_reusable ? ` · ${int(sm.not_reusable)} not reusable` : ""}`
        : `of ${int(data.audit_totals[b.key] || 0)} audited`;
      tile(`${b.short_title || b.title} covered`, series, note, int, now,
        now - (data.audit_at[`${b.key}@1`] || 0), now - (data.audit_at[`${b.key}@7`] || 0),
        null, `textbooks.html#book=${encodeURIComponent(b.key)}`);
    });
  }

  if (H.unused_imports != null) {
    tile("Candidate unused imports", null,
      "by what declarations mention (Lean census)", int, H.unused_imports, 0, 0,
      `of ${int(H.imports || 0)} checked imports`, "modules.html#sort=unused_imports");
  }

  // ---- exact Tokei source-history breakdown (when tools/stats data.json is present) -----------
  const tokeiRoot = document.getElementById("tokei-section");
  if (tokeiRoot && tokei && Array.isArray(tokei.categories) && tokei.categories.length) {
    const catColors = ["var(--s1)", "var(--s3)", "var(--s4)", "var(--s7)", "var(--other)"];
    const tot = tokei.totals;
    const d1 = tokei.delta_1d || {}, d7 = tokei.delta_7d || {};
    const bar = V.meter(
      tokei.categories.map((c, i) => [c.label, c.code, catColors[i % catColors.length]]),
      tot.code,
    );
    const bodyRows = tokei.categories.map((c, i) =>
      `<tr><td><span class="key" style="background:${catColors[i % catColors.length]}"></span>${esc(c.label)}</td>` +
      `<td class="r">${int(c.code)}</td><td class="r">${int(c.comments)}</td>` +
      `<td class="r">${int(c.blanks)}</td><td class="r">${int(c.lines)}</td>` +
      `<td class="r">${int(c.files)}</td></tr>`
    ).join("");
    const footRow =
      `<tfoot><tr><td>All tracked Lean files</td>` +
      `<td class="r">${int(tot.code)}</td><td class="r">${int(tot.comments)}</td>` +
      `<td class="r">${int(tot.blanks)}</td><td class="r">${int(tot.lines)}</td>` +
      `<td class="r">${int(tot.files)}</td></tr></tfoot>`;
    const headShort = tokei.head ? ` · <code>${esc(tokei.head.slice(0, 10))}</code>` : "";
    tokeiRoot.innerHTML =
      `<section class="card tokei-card" id="tokei" aria-label="Exact Tokei source breakdown">` +
      `<div class="tokei-head"><div><h2>Exact Lean source breakdown (${esc(tokei.tokei)})</h2>` +
      `<div class="small num">Snapshot ${esc(tokei.date)} UTC${headShort} · Code: <b>${signed(d1.code || 0, human)}</b> 1d, <b>${signed(d7.code || 0, human)}</b> 7d across ${int(tokei.days)} daily snapshots</div></div>` +
      `<div class="tokei-links">` +
      `<a href="${esc(tokei.csv_url)}" download>Download CSV</a>` +
      `<a href="${esc(tokei.json_url)}">JSON</a>` +
      `<a href="${esc(tokei.dashboard_url)}">Full daily series →</a>` +
      `</div></div>` +
      `${bar}` +
      `<div class="tokei-table-wrap"><table><thead><tr>` +
      `<th scope="col">Category</th><th scope="col" class="r">Code</th>` +
      `<th scope="col" class="r">Comments</th><th scope="col" class="r">Blanks</th>` +
      `<th scope="col" class="r">Total lines</th><th scope="col" class="r">Files</th>` +
      `</tr></thead><tbody>${bodyRows}</tbody>${footRow}</table></div>` +
      `</section>`;
  }

  // ---- what changed -------------------------------------------------------------------------
  const digest = document.getElementById("digest");
  const lede = document.getElementById("lede");
  const bookByKey = new Map(auditBooks.map((b) => [b.key, b.short_title || b.title || b.key]));
  const shortMod = (m) => m.replace(/^CslibFrontier\./, "");
  const modLink = (m) => `<a href="modules.html#m=${encodeURIComponent(shortMod(m))}">${esc(shortMod(m))}</a>`;
  function list(items, render, empty = "Nothing in this window.") {
    return items.length ? `<ol>${items.map(render).join("")}</ol>` : `<p class="empty">${empty}</p>`;
  }
  function prLine(p) {
    const label = p.pr ? `<a href="${esc(V.pr(p.pr))}">#${esc(p.pr)}</a> ` : "";
    const subj = esc(p.subject.replace(/\s*\(#\d+\)\s*$/, ""));
    return `<li><span class="grow" title="${subj}">${label}${subj}</span><span class="right">${signed(p.code, human)}</span></li>`;
  }

  let currentDays = null;
  function renderChanges(days, updateUrl = false) {
    if (!Object.hasOwn(data.changes, days)) days = "1";
    currentDays = days;
    seg.querySelectorAll("button").forEach((x) => x.setAttribute("aria-pressed", String(x.dataset.days === days)));
    const c = data.changes[days];
    const span = days === "1" ? "the last 24 hours" : "the last 7 days";
    const areas = Object.entries(c.area_code).sort((a, b) => b[1] - a[1]);
    const lead = areas.length && areas[0][1] > 0 ? areas[0][0] : null;
    lede.innerHTML =
      `In ${span}, <b>${int(c.commits)}</b> commits reached <code>main</code>: ` +
      `<b>${signed(c.code, human)}</b> lines of library code, <b>${signed(c.theorems, int)}</b> theorems ` +
      `(source text), <b>${int(c.added_count)}</b> new modules and <b>${int(c.removed_count)}</b> removed` +
      (lead ? `. Most growth was in <a href="areas.html#area=${encodeURIComponent(lead)}"><b>${esc(lead)}</b></a>.` : ".");
    const maxArea = Math.max(1, ...areas.map(([, v]) => Math.abs(v)));
    let html = "";
    html += `<div class="card"><h3>Largest changes <span class="small">lines of code</span></h3>${list(c.largest, prLine)}</div>`;
    html += `<div class="card"><h3>New modules <span class="small">${int(c.added_count)}</span></h3>` +
      list(c.added.slice(0, 12), ([m, n]) => `<li><span class="grow">${modLink(m)}</span><span class="right">+${human(n)}</span></li>`) + `</div>`;
    if (c.removed_count > 0 && Array.isArray(c.removed) && c.removed.length) {
      html += `<div class="card"><h3>Removed modules <span class="small">${int(c.removed_count)}</span></h3>` +
        list(c.removed.slice(0, 12), ([m, n]) =>
          `<li><span class="grow" title="${esc(shortMod(m))}"><code class="small">${esc(shortMod(m))}</code></span><span class="right">−${human(n)}</span></li>`) +
        `</div>`;
    }
    html += `<div class="card"><h3>Growth by area</h3>` +
      (areas.length ? `<ol>` + areas.map(([a, v]) =>
        `<li><span class="grow"><a href="areas.html#area=${encodeURIComponent(a)}">${key(a)}${esc(a)}</a></span>` +
        `<span style="flex:1.1;display:flex;align-items:center"><span style="display:block;height:8px;border-radius:2px;width:${(100 * Math.abs(v) / maxArea).toFixed(1)}%;background:${V.areaColor(a)};opacity:${v < 0 ? 0.45 : 1}"></span></span>` +
        `<span class="right">${signed(v, human)}</span></li>`).join("") + `</ol>`
        : `<p class="empty">No area changes in this window.</p>`) + `</div>`;
    html += `<div class="card"><h3>Grew the most</h3>` +
      list(c.grown, ([m, n]) => `<li><span class="grow">${modLink(m)}</span><span class="right">${signed(n, human)}</span></li>`) + `</div>`;
    if (Array.isArray(c.shrunk) && c.shrunk.length) {
      html += `<div class="card"><h3>Shrunk / consolidated</h3>` +
        list(c.shrunk, ([m, n]) => `<li><span class="grow">${modLink(m)}</span><span class="right">${signed(n, human)}</span></li>`) + `</div>`;
    }
    const cc = data.census_changes;
    if (cc) {
      let inner = `<p class="small">Since the census of ${esc(cc.since)}: <b>${signed(cc.theorems)}</b> theorems, <b>${signed(cc.definitions)}</b> definitions.</p>`;
      if (cc.results_added) {
        inner += `<div class="section-title">New registered results (${int(cc.results_added.length)})</div>` +
          list(cc.results_added.slice(0, 12), ([id, t]) =>
            `<li><span class="grow"><a href="results.html#r=${encodeURIComponent(id)}">${esc(t)}</a></span></li>`, "None.");
      }
      if (cc.results_removed && cc.results_removed.length) {
        inner += `<div class="section-title">Removed or renamed results (${int(cc.results_removed.length)})</div>` +
          list(cc.results_removed.slice(0, 8), (id) => `<li><span class="grow"><code class="small">${esc(id)}</code></span></li>`);
      }
      if (cc.audit) {
        const auditTotal = cc.audit_count != null ? cc.audit_count : cc.audit.length;
        inner += `<div class="section-title">Audit rows that changed (${int(auditTotal)})</div>` +
          list(cc.audit.slice(0, 12), ([book, id, from, to]) => {
            const bLabel = bookByKey.get(book) || book;
            const href = `textbooks.html#book=${encodeURIComponent(book)}&q=${encodeURIComponent(id)}`;
            return `<li><span class="grow"><a href="${href}">${esc(bLabel)} ${esc(id)}</a></span>` +
              `<span class="right">${esc(from || "new")} → ${esc(to)}</span></li>`;
          }, "None.");
      }
      html += `<div class="card"><h3>Lean census, night over night</h3>${inner}</div>`;
    } else {
      html += `<div class="card"><h3>Lean census, night over night</h3><p class="empty">The census compares two nightly runs; this appears once the series has a second night.</p></div>`;
    }
    html += `<div class="card"><h3>Most recent</h3>${list(c.recent.slice(0, 10), prLine)}</div>`;
    digest.innerHTML = html;
    if (updateUrl) {
      V.setHash({ days: days === "1" ? "" : days });
    }
  }

  const seg = document.getElementById("window");
  seg.querySelectorAll("button").forEach((b) => {
    b.onclick = () => renderChanges(b.dataset.days, true);
  });

  // ---- growth by area -----------------------------------------------------------------------
  V.stackedArea(document.getElementById("growth"), dates, meta.areas, rows.map((r) => r.area_code),
    { label: "Library code by area over time", height: 340 });
  const tbl = document.getElementById("growth-table");
  document.getElementById("growth-toggle").onclick = (ev) => {
    const open = tbl.hidden;
    tbl.hidden = !open;
    ev.target.textContent = open ? "Hide table" : "Show as table";
    if (open && !tbl.innerHTML) {
      tbl.innerHTML =
        `<table><thead><tr><th>Date</th>${meta.areas.map((a) => `<th class="r">${esc(a)}</th>`).join("")}<th class="r">Total</th></tr></thead><tbody>` +
        rows.map((r, i) => `<tr><td>${date(dates[i])}</td>${r.area_code.map((v) => `<td class="r">${int(v)}</td>`).join("")}<td class="r">${int(r.area_code.reduce((s, v) => s + v, 0))}</td></tr>`).join("") +
        `</tbody></table>`;
    }
  };

  // ---- chart gallery ------------------------------------------------------------------------
  const gal = document.getElementById("gallery");
  let ghtml = "";
  data.sections.forEach((sec) => {
    const charts = data.charts.filter((c) => c.section === sec);
    if (!charts.length) return;
    ghtml += `<h3 style="margin:22px 0 10px">${esc(sec)}</h3><div class="gallery">`;
    charts.forEach((c) => {
      const f = c.files;
      let media;
      if (f.mp4) {
        media = `<video controls loop muted playsinline preload="metadata"${f.png ? ` poster="${esc(f.png)}"` : ""}><source src="${esc(f.mp4)}" type="video/mp4"></video>`;
      } else {
        media = `<a href="${esc(f.png)}"><picture>${f.dark ? `<source srcset="${esc(f.dark)}" media="(prefers-color-scheme: dark)">` : ""}<img src="${esc(f.png)}" alt="${esc(c.title)}: ${esc(c.question)}" loading="lazy" data-light="${esc(f.png)}" data-dark="${esc(f.dark || f.png)}"></picture></a>`;
      }
      const files = Object.entries(f).filter(([k]) => k !== "dark").map(([k, v]) =>
        `<a href="${esc(v)}"${k === "png" && f.dark ? ` data-light="${esc(f.png)}" data-dark="${esc(f.dark)}"` : ""}>${esc(k.toUpperCase())}</a>`
      ).join("");
      const atlasCta = (c.name === "atlas" || c.name === "atlas-poster")
        ? ` <a href="atlas.html"><b>Interactive Atlas →</b></a>`
        : "";
      ghtml += `<figure id="${esc(c.name)}" class="${c.wide ? "wide" : ""}">${media}<figcaption><b>${esc(c.title)}</b>` +
        `<div class="q">${esc(c.question)}</div><div class="how">${esc(c.reading)}</div><div class="files">${files}${atlasCta}</div></figcaption></figure>`;
    });
    ghtml += `</div>`;
  });
  gal.innerHTML = ghtml;

  function syncImages() {
    const t = document.documentElement.dataset.theme;
    const osDark = !t && window.matchMedia && window.matchMedia("(prefers-color-scheme: dark)").matches;
    const wantDark = t === "dark" || osDark;
    gal.querySelectorAll("img[data-dark]").forEach((img) => {
      const src = t === "dark" ? img.dataset.dark : t === "light" ? img.dataset.light : null;
      const source = img.parentElement.querySelector("source");
      if (src) { if (source) source.media = "not all"; img.src = src; }
      else if (source) source.media = "(prefers-color-scheme: dark)";
      const link = img.closest("a");
      if (link) link.href = wantDark ? img.dataset.dark : img.dataset.light;
    });
    gal.querySelectorAll("a[data-dark]").forEach((a) => {
      a.href = wantDark ? a.dataset.dark : a.dataset.light;
    });
  }
  document.addEventListener("themechange", syncImages);
  if (window.matchMedia) {
    window.matchMedia("(prefers-color-scheme: dark)").addEventListener("change", syncImages);
  }
  syncImages();

  // ---- URL-hash state & anchor navigation ---------------------------------------------------
  const ANCHORS = new Set(["charts", "tokei", "what-changed", "growth-section", "growth"]);
  function applyHash() {
    const raw = location.hash.slice(1);
    if (ANCHORS.has(raw) || (raw && document.getElementById(raw) && !raw.includes("="))) {
      if (currentDays == null) renderChanges("1", false);
      const el = document.getElementById(raw);
      if (el) el.scrollIntoView({ behavior: "smooth", block: "start" });
      return;
    }
    const h = V.getHash();
    const wantDays = Object.hasOwn(data.changes, h.days) ? h.days : "1";
    renderChanges(wantDays, false);
  }
  applyHash();
  window.addEventListener("hashchange", applyHash);
})();
