// Quality Observatory: six north-star health metrics rebuilt from git history and Lean source.
"use strict";
(() => {
  const { data, meta, int, human, signed, esc, key, source, pr, sparkline, getHash, setHash } = V;
  V.header("Quality");

  const Q = data.quality || {};
  const TOT = Q.totals || { modules: 0, lines: 0, code: 0 };
  const PH = Q.proof_health || {};
  const CAMP = Q.campaign_18835 || {};
  const ID = Q.idioms || {};
  const TOPO = Q.topology || {};
  const MONO = Q.monoliths || {};
  const TOOL = Q.allowlists_and_tooling || {};
  const AREAS = Q.areas || [];

  const pct = (v) => (v == null ? "0%" : `${Number(v).toFixed(1)}%`);
  const modShort = (m) => String(m || "").replace(/^CslibFrontier\./, "");
  const modLink = (m) => `modules.html#m=${encodeURIComponent(modShort(m))}`;
  const areaLink = (a) => `areas.html#area=${encodeURIComponent(a)}`;

  // ---- 1. Six north-star health tiles ----------------------------------------------------------
  const tileRoot = document.getElementById("qual-tiles");
  const c1Target = ((CAMP.checkpoints || [])[0] || {}).target || 50000;
  const linkedSaved = CAMP.campaign_tagged_saved || 0;
  const c1Pct = CAMP.available && c1Target > 0
    ? Math.max(0, (100 * linkedSaved) / c1Target)
    : 0;

  const tiles = [
    {
      label: "1. Proof-body lines",
      value: human(PH.total_proof_lines || 0),
      delta: `<b>${int(PH.total_proofs || 0)}</b> proofs · median <b>${PH.median ?? 0}</b> · p95 <b>${PH.p95 ?? 0}</b>`,
      note: `${int(PH.over_100 || 0)} proofs >100L (${int(PH.over_200 || 0)} >200L) · scripts/proof_lengths.py`,
      href: "#qual-areas",
    },
    {
      label: "2. #18835 Campaign progress",
      value: CAMP.available ? signed(-linkedSaved, human) : "—",
      delta: CAMP.available
        ? `<b>${int(CAMP.campaign_tagged_commits || 0)}</b> linked commits · <b>${c1Pct.toFixed(1)}%</b> of 50K checkpoint`
        : "Baseline 913c03fc6f not present in checkout history",
      note: CAMP.available
        ? `repo-wide refactors: ${signed(-(CAMP.refactor_net_saved || 0), human)} across ${int(CAMP.refactor_commits || 0)} commits · total delta ${signed(CAMP.repo_net_delta || 0, human)}`
        : `total proof delta vs ${CAMP.baseline_sha || "913c03fc6f"}: ${signed(CAMP.repo_net_delta || 0, human)}`,
      href: "#qual-campaign",
    },
    {
      label: "3. grind adoption & idioms",
      value: pct(ID.grind_file_pct || 0),
      delta: `<b>${int(ID.grind_files || 0)}</b>/${int(TOT.modules || 0)} modules · <b>${int(ID.grind_calls || 0)}</b> calls · <b>${int(ID.scoped_grind_tags || 0)}</b> scoped`,
      note: `smells: ${int(ID.erw || 0)} erw · ${int(ID.unfold || 0)} unfold · ${int(ID.by_cases || 0)} by_cases (${ID.smell_per_10k_code ?? 0}/10K code)`,
      href: "#tab=smells",
      tab: "smells",
    },
    {
      label: "4. Leaf-module ratio",
      value: pct(TOPO.leaf_pct || 0),
      delta: `<b>${int(TOPO.leaf_count || 0)}</b>/${int(TOPO.total_modules || 0)} ≤1-importer · <b>${int(TOPO.zero_importer_count || 0)}</b> isolated (${pct(TOPO.zero_importer_pct || 0)})`,
      note: `excl. CslibFrontier.Init · max direct fan-in ${int(TOPO.max_fan_in || 0)} · p95 ${TOPO.p95_fan_in ?? 0}`,
      href: "#tab=hubs",
      tab: "hubs",
    },
    {
      label: "5. Monoliths (≥1,500L)",
      value: int(MONO.ge_1500_count || 0),
      delta: `<b>${int(MONO.gt_2000_count || 0)}</b> modules >2,000L (${Number(MONO.gt_2000_pct || 0).toFixed(2)}%)`,
      note: `max file ${int(MONO.max_lines || 0)}L · median ${MONO.median_lines ?? 0}L · p95 ${MONO.p95_lines ?? 0}L`,
      href: "#tab=monoliths",
      tab: "monoliths",
    },
    {
      label: "6. Allowlists & scripts/",
      value: int(TOOL.allowlist_total || 0),
      delta: `<b>${int(TOOL.baseline_gaps_total || 0)}</b> baseline gaps (${int(TOOL.baseline_entries_total || 0)} tracked) · <b>${int((TOOL.scripts || {}).total_files || 0)}</b> scripts/`,
      note: `${int((TOOL.scripts || {}).python_files || 0)} Python (${int((TOOL.scripts || {}).python_tests || 0)} tests) · ${human((TOOL.scripts || {}).total_lines || 0)} lines`,
      href: "#qual-tooling",
    },
  ];

  tiles.forEach((t) => {
    const el = document.createElement("a");
    el.className = "card tile tile-link";
    el.href = t.href;
    el.innerHTML =
      `<div class="label"><span>${esc(t.label)}</span><span class="tile-go" aria-hidden="true">→</span></div>` +
      `<div class="value num">${esc(t.value)}</div>` +
      `<div class="delta num">${t.delta}</div>` +
      `<div class="note">${esc(t.note)}</div>`;
    if (t.tab) {
      el.addEventListener("click", (ev) => {
        ev.preventDefault();
        state.tab = t.tab;
        syncHash();
        renderExplorer();
        document.getElementById("qual-explorer").scrollIntoView({ behavior: "smooth", block: "start" });
      });
    }
    tileRoot.appendChild(el);
  });

  // ---- 2. #18835 Compression Campaign Progress -------------------------------------------------
  const campEl = document.getElementById("qual-campaign-body");
  if (!CAMP.available) {
    campEl.innerHTML = `<p class="small">Campaign baseline <code>${esc(CAMP.baseline_sha || "913c03fc6f")}</code> is not in this checkout’s first-parent history.</p>`;
  } else {
    const bars = (CAMP.checkpoints || []).map((cp) => {
      const target = cp.target || 1;
      const ratio = Math.max(0, Math.min(100, (100 * linkedSaved) / target));
      const rem = Math.max(0, target - linkedSaved);
      return `<div class="qual-ms">` +
        `<div class="qual-ms-head"><span><b>${esc(cp.label)}</b> <span class="small">(${esc(cp.note)})</span></span>` +
        `<span class="num small"><b>${int(linkedSaved)}</b> / ${int(target)} (${ratio.toFixed(1)}%${rem ? ` · ${int(rem)} to go` : " · reached"})</span></div>` +
        `<div class="qual-bar"><span style="width:${ratio.toFixed(2)}%"></span></div>` +
        `</div>`;
    }).join("");

    const repoContextNote =
      `Only commits referencing <code>#18835</code>/<code>#18890</code> are credited toward checkpoints above ` +
      `(<b>${int(linkedSaved)}</b> net lines across <b>${int(CAMP.campaign_tagged_commits || 0)}</b> commits). ` +
      `Repository-wide context since <code>${esc(CAMP.baseline_sha)}</code>: <b>${int(CAMP.refactor_commits || 0)}</b> ` +
      `<code>refactor…</code> commits changed proof lines by <b>${signed(-(CAMP.refactor_net_saved || 0), int)}</b>; ` +
      `across all <b>${int(CAMP.total_commits_since_baseline || 0)}</b> commits, total proof lines moved from ` +
      `<b>${int(CAMP.baseline_proof_lines)}</b> to <b>${int(CAMP.current_proof_lines)}</b> (` +
      `<b>${signed(CAMP.repo_net_delta, int)}</b>).`;

    const savesRows = (CAMP.top_saves || []).map((r) => {
      const prHtml = r.pr
        ? `<a href="${esc(pr(r.pr))}" target="_blank" rel="noopener">#${r.pr}</a>`
        : `<a href="${esc(meta.repoUrl ? `${meta.repoUrl}/commit/${r.sha}` : "#")}" target="_blank" rel="noopener"><code>${esc(r.sha)}</code></a>`;
      const tagPill = r.tagged ? ` <span class="tbadge tb-ok tbadge-sm">#18835</span>` : "";
      return `<tr>` +
        `<td class="num">${prHtml}</td>` +
        `<td class="num">${esc(r.date)}</td>` +
        `<td>${esc(r.subject)}${tagPill}</td>` +
        `<td class="num">${int(r.before)}</td>` +
        `<td class="num">${int(r.after)}</td>` +
        `<td class="num"><b>${signed(-r.saved, int)}</b></td>` +
        `</tr>`;
    }).join("");

    campEl.innerHTML =
      `<div class="qual-camp-grid">` +
      `<div>${bars}<p class="small" style="margin:10px 0 0">${repoContextNote}</p></div>` +
      `<div class="qual-spark-box"><div class="small" style="margin-bottom:6px"><b>Cumulative repo-wide refactor proof lines removed</b></div>` +
      `<svg id="qual-camp-spark" aria-label="Cumulative repo-wide refactor proof lines removed"></svg></div>` +
      `</div>` +
      (savesRows
        ? `<details class="qual-details" open><summary><b>Top proof-saving refactor commits since ${esc(CAMP.baseline_sha)}</b> (${(CAMP.top_saves || []).length})</summary>` +
          `<div class="qual-table-wrap"><table class="qual-table"><thead><tr>` +
          `<th>PR / SHA</th><th>Date</th><th>Commit</th><th class="num">Before</th><th class="num">After</th><th class="num">Delta</th>` +
          `</tr></thead><tbody>${savesRows}</tbody></table></div></details>`
        : "");

    const ser = CAMP.series || { dates: [], cumulative_saved: [] };
    const sparkSvg = document.getElementById("qual-camp-spark");
    if (sparkSvg && ser.dates && ser.dates.length >= 2) {
      sparkline(sparkSvg, ser.dates, ser.cumulative_saved, int);
    } else if (sparkSvg) {
      sparkSvg.parentElement.innerHTML = `<div class="small">Cumulative trend populates once refactors span two UTC days.</div>`;
    }
  }

  // ---- 3. Per-Area Quality Matrix --------------------------------------------------------------
  let areaSort = { col: "proof_lines", dir: -1 };
  const areaCols = [
    ["area", "Area", false],
    ["modules", "Modules", true],
    ["proof_lines", "Proof lines", true],
    ["median_proof", "Median", true],
    ["p95_proof", "p95", true],
    ["over_100", ">100L", true],
    ["grind_pct", "grind %", true],
    ["erw", "erw", true],
    ["unfold", "unfold", true],
    ["by_cases", "by_cases", true],
    ["smell_per_10k", "Smells/10K", true],
    ["leaf_pct", "Leaves %", true],
    ["ge_1500", "≥1.5K", true],
    ["gt_2000", ">2K", true],
  ];

  function renderAreasTable() {
    const sorted = [...AREAS].sort((a, b) => {
      const av = a[areaSort.col], bv = b[areaSort.col];
      if (typeof av === "string") return areaSort.dir * av.localeCompare(bv);
      return areaSort.dir * ((av || 0) - (bv || 0));
    });
    const head = areaCols.map(([col, label, num]) => {
      const active = areaSort.col === col;
      const arrow = active ? (areaSort.dir < 0 ? " ↓" : " ↑") : "";
      return `<th class="${num ? "num " : ""}qual-sort${active ? " is-sorted" : ""}" data-col="${col}" tabindex="0">${esc(label)}${arrow}</th>`;
    }).join("");
    const body = sorted.map((a) => `<tr>` +
      `<td>${key(a.area)}<a href="${esc(areaLink(a.area))}">${esc(a.area)}</a> ` +
      `<button type="button" class="qual-mini-btn" data-filter-area="${esc(a.area)}" title="Filter tables below to ${esc(a.area)}">filter</button></td>` +
      `<td class="num">${int(a.modules)}</td>` +
      `<td class="num">${int(a.proof_lines)}</td>` +
      `<td class="num">${a.median_proof}</td>` +
      `<td class="num">${a.p95_proof}</td>` +
      `<td class="num">${int(a.over_100)}</td>` +
      `<td class="num">${pct(a.grind_pct)}</td>` +
      `<td class="num">${int(a.erw)}</td>` +
      `<td class="num">${int(a.unfold)}</td>` +
      `<td class="num">${int(a.by_cases)}</td>` +
      `<td class="num">${Number(a.smell_per_10k || 0).toFixed(1)}</td>` +
      `<td class="num">${pct(a.leaf_pct)}</td>` +
      `<td class="num">${int(a.ge_1500)}</td>` +
      `<td class="num">${int(a.gt_2000)}</td>` +
      `</tr>`).join("");

    const wrap = document.getElementById("qual-areas-table");
    wrap.innerHTML = `<table class="qual-table"><thead><tr>${head}</tr></thead><tbody>${body}</tbody></table>`;
    wrap.querySelectorAll("th[data-col]").forEach((th) => {
      const toggle = () => {
        const c = th.dataset.col;
        if (areaSort.col === c) areaSort.dir = -areaSort.dir;
        else areaSort = { col: c, dir: c === "area" ? 1 : -1 };
        renderAreasTable();
      };
      th.addEventListener("click", toggle);
      th.addEventListener("keydown", (ev) => { if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); toggle(); } });
    });
    wrap.querySelectorAll("[data-filter-area]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.area = state.area === btn.dataset.filterArea ? "" : btn.dataset.filterArea;
        areaSel.value = state.area;
        syncHash();
        renderExplorer();
        document.getElementById("qual-explorer").scrollIntoView({ behavior: "smooth", block: "start" });
      });
    });
  }

  // ---- 4. Interactive Drill-Down Explorer (Monoliths / Hubs / Longest Proofs / Smells) ---------
  const VALID_TABS = new Set(["monoliths", "hubs", "proofs", "smells"]);
  const state = { tab: "monoliths", area: "", q: "" };

  function readHash() {
    const h = getHash();
    if (h.tab && VALID_TABS.has(h.tab)) state.tab = h.tab;
    else state.tab = "monoliths";
    state.area = h.area || "";
    state.q = h.q || "";
  }
  function syncHash() {
    setHash({
      tab: state.tab !== "monoliths" ? state.tab : "",
      area: state.area,
      q: state.q,
    });
  }
  readHash();

  const tabBar = document.getElementById("qual-tabs");
  const areaSel = document.getElementById("qual-area");
  const qInput = document.getElementById("qual-q");
  const countEl = document.getElementById("qual-count");
  const tableEl = document.getElementById("qual-explorer-table");

  areaSel.innerHTML = `<option value="">All areas</option>` +
    AREAS.map((a) => `<option value="${esc(a.area)}">${esc(a.area)}</option>`).join("");
  areaSel.value = state.area;
  qInput.value = state.q;

  const TAB_DEFS = [
    ["monoliths", `Monoliths ≥1.5K (${int(MONO.ge_1500_count || 0)})`],
    ["hubs", `Top Fan-In Hubs (${(TOPO.top_hubs || []).length})`],
    ["proofs", `Longest Proofs (${(PH.top_long_proofs || []).length})`],
    ["smells", `Tactic-Smell Leads (${(ID.top_smell_modules || []).length})`],
  ];
  tabBar.innerHTML = TAB_DEFS.map(([id, label]) =>
    `<button type="button" data-tab="${id}" aria-pressed="${state.tab === id}">${esc(label)}</button>`
  ).join("");

  tabBar.querySelectorAll("button").forEach((btn) => {
    btn.addEventListener("click", () => {
      state.tab = btn.dataset.tab;
      syncHash();
      renderExplorer();
    });
  });
  areaSel.addEventListener("change", () => {
    state.area = areaSel.value;
    syncHash();
    renderExplorer();
  });
  qInput.addEventListener("input", () => {
    state.q = qInput.value.trim();
    syncHash();
    renderExplorer();
  });

  function filterRows(rows, textFn) {
    const q = state.q.toLowerCase();
    return rows.filter((r) => {
      if (state.area && r.area !== state.area) return false;
      if (q && !textFn(r).toLowerCase().includes(q)) return false;
      return true;
    });
  }

  function renderExplorer() {
    tabBar.querySelectorAll("button").forEach((b) => {
      b.setAttribute("aria-pressed", String(b.dataset.tab === state.tab));
    });

    if (state.tab === "monoliths") {
      const rows = filterRows(MONO.modules || [], (r) => `${r.module} ${r.path} ${r.area}`);
      countEl.textContent = `Showing ${int(rows.length)} of ${int((MONO.modules || []).length)} modules ≥1,500 lines (${int(MONO.gt_2000_count || 0)} >2,000 lines).`;
      const body = rows.slice(0, 200).map((r) => {
        const cap = r.lines > (MONO.cap_threshold || 2000)
          ? ` <span class="tbadge tb-warn tbadge-sm">&gt;2K</span>`
          : "";
        return `<tr>` +
          `<td>${key(r.area)}<a href="${esc(modLink(r.module))}">${esc(modShort(r.module))}</a>${cap} ` +
          `<a class="src-ln small" href="${esc(source(r.path))}" target="_blank" rel="noopener">src</a></td>` +
          `<td class="num"><b>${int(r.lines)}</b></td>` +
          `<td class="num">${int(r.code)}</td>` +
          `<td class="num">${int(r.proof_lines)}</td>` +
          `<td class="num">${int(r.proof_count)}</td>` +
          `<td class="num">${int(r.grind_calls)}</td>` +
          `<td class="num">${int(r.erw)} / ${int(r.unfold)} / ${int(r.by_cases)}</td>` +
          `<td class="num">${int(r.fan_in)}</td>` +
          `</tr>`;
      }).join("");
      tableEl.innerHTML = `<table class="qual-table"><thead><tr>` +
        `<th>Module</th><th class="num">Lines</th><th class="num">Code</th><th class="num">Proof L</th>` +
        `<th class="num">Proofs</th><th class="num">grind calls</th><th class="num">erw / unf / by_c</th><th class="num">Fan-in</th>` +
        `</tr></thead><tbody>${body || '<tr><td colspan="8" class="small">No matching monoliths.</td></tr>'}</tbody></table>` +
        (rows.length > 200 ? `<p class="small" style="margin:8px 0 0">Showing first 200 matches; narrow with area or search filter.</p>` : "");
    } else if (state.tab === "hubs") {
      const rows = filterRows(TOPO.top_hubs || [], (r) => `${r.module} ${r.path} ${r.area}`);
      countEl.textContent = `Showing ${int(rows.length)} top rebuild-reach hubs (excluding CslibFrontier.Init).`;
      const body = rows.map((r) => `<tr>` +
        `<td>${key(r.area)}<a href="${esc(modLink(r.module))}">${esc(modShort(r.module))}</a> ` +
        `<a class="src-ln small" href="${esc(source(r.path))}" target="_blank" rel="noopener">src</a></td>` +
        `<td class="num">${int(r.fan_in)}</td>` +
        `<td class="num"><b>${int(r.reach)}</b></td>` +
        `<td class="num">${pct(r.reach_pct)}</td>` +
        `<td class="num">${int(r.lines)}</td>` +
        `<td class="num">${int(r.code)}</td>` +
        `</tr>`).join("");
      tableEl.innerHTML = `<table class="qual-table"><thead><tr>` +
        `<th>Hub module</th><th class="num">Direct importers</th><th class="num">Transitive reach</th>` +
        `<th class="num">Library %</th><th class="num">Lines</th><th class="num">Code</th>` +
        `</tr></thead><tbody>${body || '<tr><td colspan="6" class="small">No matching hubs.</td></tr>'}</tbody></table>`;
    } else if (state.tab === "proofs") {
      const rows = filterRows(PH.top_long_proofs || [], (r) => `${r.name} ${r.module} ${r.path} ${r.area}`);
      countEl.textContent = `Showing ${int(rows.length)} longest handwritten theorem/lemma bodies (from scripts/proof_lengths.py).`;
      const body = rows.map((r) => `<tr>` +
        `<td>${key(r.area)}<code>${esc(r.name)}</code></td>` +
        `<td><a href="${esc(modLink(r.module))}">${esc(modShort(r.module))}</a> ` +
        `<a class="src-ln small" href="${esc(source(r.path, r.line))}" target="_blank" rel="noopener">#L${r.line}</a></td>` +
        `<td class="num"><b>${int(r.lines)}</b></td>` +
        `</tr>`).join("");
      tableEl.innerHTML = `<table class="qual-table"><thead><tr>` +
        `<th>Declaration</th><th>Module &amp; source</th><th class="num">Body lines</th>` +
        `</tr></thead><tbody>${body || '<tr><td colspan="3" class="small">No matching proofs.</td></tr>'}</tbody></table>`;
    } else {
      const rows = filterRows(ID.top_smell_modules || [], (r) => `${r.module} ${r.path} ${r.area}`);
      countEl.textContent = `Showing ${int(rows.length)} modules with highest comment/string-masked erw + unfold + by_cases counts (#18835 leads).`;
      const body = rows.map((r) => `<tr>` +
        `<td>${key(r.area)}<a href="${esc(modLink(r.module))}">${esc(modShort(r.module))}</a> ` +
        `<a class="src-ln small" href="${esc(source(r.path))}" target="_blank" rel="noopener">src</a></td>` +
        `<td class="num"><b>${int(r.smells)}</b></td>` +
        `<td class="num">${int(r.erw)}</td>` +
        `<td class="num">${int(r.unfold)}</td>` +
        `<td class="num">${int(r.by_cases)}</td>` +
        `<td class="num">${int(r.grind_calls)}</td>` +
        `<td class="num">${int(r.proof_lines)}</td>` +
        `</tr>`).join("");
      tableEl.innerHTML = `<table class="qual-table"><thead><tr>` +
        `<th>Module</th><th class="num">Total</th><th class="num">erw</th><th class="num">unfold</th>` +
        `<th class="num">by_cases</th><th class="num">grind calls</th><th class="num">Proof L</th>` +
        `</tr></thead><tbody>${body || '<tr><td colspan="7" class="small">No matching modules.</td></tr>'}</tbody></table>`;
    }
  }

  // ---- 5. Allowlists, Baseline Debt & scripts/ Footprint ---------------------------------------
  const alRows = (TOOL.allowlists || []).map((a) => {
    const cls = a.entries === 0 ? "tb-ok" : "tb-warn";
    return `<li><span><a href="${esc(source(a.path))}" target="_blank" rel="noopener"><code>${esc(a.path)}</code></a> ` +
      `<span class="small">· ${esc(a.label)}</span></span>` +
      `<span class="tbadge ${cls} tbadge-sm num">${int(a.entries)}</span></li>`;
  }).join("");

  const blRows = (TOOL.baselines || []).map((b) => {
    const cls = b.gaps === 0 ? "tb-ok" : "tb-warn";
    const extra = b.entries > b.gaps
      ? ` <span class="small">(${int(b.entries)} tracked, ${int(b.gaps)} gap${b.gaps === 1 ? "" : "s"})</span>`
      : "";
    return `<li><span><a href="${esc(source(b.path))}" target="_blank" rel="noopener"><code>${esc(b.path)}</code></a>${extra}</span>` +
      `<span class="tbadge ${cls} tbadge-sm num">${int(b.gaps)}</span></li>`;
  }).join("");

  const sc = TOOL.scripts || {};
  const tl = TOOL.tools || {};
  document.getElementById("qual-tooling-grid").innerHTML =
    `<div class="card qual-tool-card"><h3>Allowlists (${int(TOOL.allowlist_total || 0)} entries)</h3>` +
    `<ul class="qual-kv-list">${alRows}</ul></div>` +
    `<div class="card qual-tool-card"><h3>Baseline JSON debt (${int(TOOL.baseline_gaps_total || 0)} gaps)</h3>` +
    `<ul class="qual-kv-list">${blRows}</ul></div>` +
    `<div class="card qual-tool-card"><h3>Repository tooling footprint</h3>` +
    `<ul class="qual-kv-list">` +
    `<li><span><code>scripts/</code> total files</span><b class="num">${int(sc.total_files || 0)}</b></li>` +
    `<li><span><code>scripts/</code> Python scripts (non-test)</span><b class="num">${int(sc.python_non_test || 0)}</b></li>` +
    `<li><span><code>scripts/</code> Python test files</span><b class="num">${int(sc.python_tests || 0)}</b></li>` +
    `<li><span><code>scripts/</code> shell &amp; Lean helpers</span><b class="num">${int(sc.shell_files || 0)} .sh · ${int(sc.lean_files || 0)} .lean</b></li>` +
    `<li><span><code>scripts/</code> total lines</span><b class="num">${int(sc.total_lines || 0)}</b></li>` +
    `<li><span><code>tools/</code> total files</span><b class="num">${int(tl.total_files || 0)}</b></li>` +
    `</ul></div>`;

  renderAreasTable();
  renderExplorer();
  window.addEventListener("hashchange", () => {
    readHash();
    areaSel.value = state.area;
    qInput.value = state.q;
    renderExplorer();
  });
})();
