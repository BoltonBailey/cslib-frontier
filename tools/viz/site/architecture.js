// Library Architecture & Cross-Domain Dependency Map:
// Interactive 12-area layered dependency graph with Foundations upward-leak highlighting,
// clickable cross-domain bridge inspector, #18835/#18890 & monolith burn-down curve,
// and searchable/sortable hub, fan-out, bridge, upward-leak, and monolith explorer.
"use strict";
(() => {
  const {
    data, meta, int, human, signed, date, esc, key, areaColor,
    source, pr, showTip, hideTip, getHash, setHash,
  } = V;
  V.header("Architecture");

  const A = data.architecture;
  if (!A) return;
  const S = A.summary;
  const CAMP = A.campaign || { available: false };
  const areaByName = new Map(A.areas.map((a) => [a.name, a]));
  const edgeByPair = new Map(A.area_edges.map((e) => [`${e.from}->${e.to}`, e]));

  // `short` is already stripped of `CslibFrontier.` in `architecture.py`, matching `site_data.modules()`.
  const modShort = (m) => String(m || "").replace(/^CslibFrontier\./, "");
  const modLink = (m) => {
    const s = modShort(m);
    return `<a href="modules.html#m=${encodeURIComponent(s)}"><code>${esc(s)}</code></a>`;
  };
  const srcLink = (path, line, label) => {
    const href = source(path, line);
    const txt = label || (line ? `${path}#L${line}` : path);
    return meta.repoUrl
      ? `<a class="small" href="${esc(href)}" target="_blank" rel="noopener">${esc(txt)}</a>`
      : `<span class="small muted">${esc(txt)}</span>`;
  };

  // ---- state synced with URL hash -----------------------------------------------------------
  const VALID_TABS = new Set(["hubs", "bridges", "fanout", "leaks", "monoliths"]);
  const state = {
    view: "graph",        // "graph" | "matrix"
    edgeFilter: "all",    // "all" | "leaks" | "heavy"
    focusArea: "",        // selected area node
    from: "",             // selected directed edge source
    to: "",               // selected directed edge target
    burnWindow: "30",     // "14" | "30" | "all"
    tab: "hubs",
    area: "",
    q: "",
    sortCol: "",
    sortDir: -1,
  };

  function loadHash() {
    state.view = "graph";
    state.edgeFilter = "all";
    state.focusArea = "";
    state.from = "";
    state.to = "";
    state.burnWindow = "30";
    state.tab = "hubs";
    state.area = "";
    state.q = "";
    state.sortCol = "";
    state.sortDir = -1;
    const h = getHash();
    if (h.view === "graph" || h.view === "dag") state.view = "graph";
    else if (h.view === "matrix") state.view = "matrix";
    if (h.ef === "all" || h.ef === "leaks" || h.ef === "heavy") state.edgeFilter = h.ef;
    if (h.focus && areaByName.has(h.focus)) state.focusArea = h.focus;
    if (h.from && h.to && edgeByPair.has(`${h.from}->${h.to}`)) {
      state.from = h.from;
      state.to = h.to;
    }
    if (h.win === "14" || h.win === "30" || h.win === "all") state.burnWindow = h.win;
    if (h.tab && VALID_TABS.has(h.tab)) state.tab = h.tab;
    if (h.area && areaByName.has(h.area)) state.area = h.area;
    if (typeof h.q === "string") state.q = h.q;
  }

  function syncHash() {
    setHash({
      view: state.view !== "graph" ? state.view : "",
      ef: state.edgeFilter !== "all" ? state.edgeFilter : "",
      focus: state.focusArea,
      from: state.from,
      to: state.to,
      win: state.burnWindow !== "30" ? state.burnWindow : "",
      tab: state.tab !== "hubs" ? state.tab : "",
      area: state.area,
      q: state.q.trim(),
    });
  }

  // ---- 1. KPI tiles -------------------------------------------------------------------------
  const tileRoot = document.getElementById("arch-tiles");
  function renderTiles() {
    const lk = CAMP.available ? CAMP.linked : null;
    const rf = CAMP.available ? CAMP.repo_refactor : null;
    const tiles = [
      {
        label: "Cross-area imports",
        value: human(S.cross_area_edges),
        delta: `<b>${S.cross_area_pct}%</b> of ${human(S.total_edges)} edges · <b>${int(S.area_edge_pairs)}</b> pairs`,
        note: `${int(S.total_modules)} library modules (excl. CslibFrontier.Init)`,
        onClick: () => document.getElementById("arch-dag-section").scrollIntoView({ behavior: "smooth" }),
      },
      {
        label: "Foundations upward leaks",
        value: int(S.upward_leak_count),
        delta: `across <b>${int(S.upward_leak_files)}</b> Foundations file${S.upward_leak_files === 1 ? "" : "s"}`,
        note: "Foundations → downstream (check_foundations_layering.py)",
        alert: S.upward_leak_count > 0,
        onClick: () => jumpToTab("leaks"),
      },
      {
        label: "High-reach library hubs",
        value: `${int(S.critical_hubs)} / ${int(S.high_hubs)}`,
        delta: `<b>≥ 1,000</b> / <b>≥ 500</b> transitive reach · max <b>${human(S.max_reach)}</b>`,
        note: "unrestricted library reach (history.reach; Lake 5 narrows rebuilds)",
        onClick: () => jumpToTab("hubs"),
      },
      {
        label: "Longest chain & leaves",
        value: int(S.longest_chain),
        delta: `<b>${S.leaf_le_1_pct}%</b> leaves (≤ 1 importer · ${human(S.leaf_le_1_count)} mods)`,
        note: "critical import depth bounding parallel builds",
        onClick: () => jumpToTab("fanout"),
      },
      {
        label: "Monoliths (> 2,000L)",
        value: int(S.monoliths_gt_2000),
        delta: `<b>${int(S.monoliths_ge_1500)}</b> near-cap (≥ 1,500L)`,
        note: "strict > 2,000L matches check_hygiene.py --max-lines 2000",
        alert: S.monoliths_gt_2000 > 0,
        onClick: () => jumpToTab("monoliths"),
      },
      {
        label: "#18835 / #18890 linked",
        value: lk ? signed(-lk.proof_saved, human) : "—",
        delta: lk
          ? `<b>${int(lk.commits)}</b> linked commits · repo refactors: <b>${signed(-rf.proof_saved, human)}</b> (${int(rf.commits)})`
          : "baseline 913c03fc6f not in shallow history",
        note: "linked campaign work separated from repo-wide refactors",
        onClick: () => document.getElementById("arch-burndown-section").scrollIntoView({ behavior: "smooth" }),
      },
    ];
    tileRoot.innerHTML = "";
    tiles.forEach((t) => {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "card tile tile-link arch-tile" + (t.alert ? " arch-tile-alert" : "");
      btn.innerHTML =
        `<div class="label"><span>${esc(t.label)}</span><span class="tile-go" aria-hidden="true">→</span></div>` +
        `<div class="value num">${esc(t.value)}</div>` +
        `<div class="delta num">${t.delta}</div>` +
        `<div class="note">${esc(t.note)}</div>`;
      btn.onclick = t.onClick;
      tileRoot.appendChild(btn);
    });
  }

  function jumpToTab(tab) {
    state.tab = tab;
    state.sortCol = "";
    syncHash();
    renderExplorer();
    document.getElementById("arch-explorer-section").scrollIntoView({ behavior: "smooth" });
  }

  // ---- 2. Interactive Layered DAG & 12×12 Matrix + Bridge Inspector -------------------------
  const dagControls = document.getElementById("arch-dag-controls");
  const dagWrap = document.getElementById("arch-dag-wrap");
  const bridgePanel = document.getElementById("arch-bridge-panel");

  function filteredEdges() {
    let edges = A.area_edges;
    if (state.edgeFilter === "leaks") {
      edges = edges.filter((e) => e.is_upward_leak);
    } else if (state.edgeFilter === "heavy") {
      edges = edges.filter((e) => e.count >= 50 || e.is_upward_leak);
    }
    if (state.focusArea) {
      edges = edges.filter((e) => e.from === state.focusArea || e.to === state.focusArea);
    }
    return edges;
  }

  function renderDagControls() {
    dagControls.innerHTML =
      `<div class="seg" role="group" aria-label="Architecture view mode">` +
      `<button type="button" data-view="graph" aria-pressed="${state.view === "graph"}">Layered graph</button>` +
      `<button type="button" data-view="matrix" aria-pressed="${state.view === "matrix"}">12×12 Matrix</button>` +
      `</div>` +
      `<div class="seg" role="group" aria-label="Edge filter">` +
      `<button type="button" data-ef="all" aria-pressed="${state.edgeFilter === "all"}">All cross-area (${int(A.area_edges.length)})</button>` +
      `<button type="button" data-ef="heavy" aria-pressed="${state.edgeFilter === "heavy"}">Major bridges (≥50) + leaks</button>` +
      `<button type="button" data-ef="leaks" aria-pressed="${state.edgeFilter === "leaks"}">Upward leaks (${int(S.upward_leak_count)})</button>` +
      `</div>` +
      (state.focusArea || state.from
        ? `<button type="button" class="chip" id="arch-reset">Clear selection</button>`
        : "");

    dagControls.querySelectorAll("button[data-view]").forEach((b) => {
      b.onclick = () => {
        state.view = b.dataset.view;
        syncHash();
        renderDagArea();
      };
    });
    dagControls.querySelectorAll("button[data-ef]").forEach((b) => {
      b.onclick = () => {
        state.edgeFilter = b.dataset.ef;
        syncHash();
        renderDagArea();
      };
    });
    const resetBtn = document.getElementById("arch-reset");
    if (resetBtn) {
      resetBtn.onclick = () => {
        state.focusArea = "";
        state.from = "";
        state.to = "";
        syncHash();
        renderDagArea();
      };
    }
  }

  function renderLayeredDag() {
    const W = 980, H = 520;
    const tiers = [[], [], []];
    A.areas.forEach((a) => {
      const t = Math.max(0, Math.min(2, a.tier));
      tiers[t].push(a);
    });

    // Tier 2 (Applied) at top, Tier 1 (Core) middle, Tier 0 (Foundation) bottom.
    const tierY = { 2: 96, 1: 266, 0: 436 };
    const boxW = 136, boxH = 58, margin = 24;
    const maxSpan = W - 2 * margin - boxW;
    const pos = new Map();
    [2, 1, 0].forEach((t) => {
      const row = tiers[t];
      const n = row.length;
      const step = n <= 1 ? 0 : Math.min(maxSpan / (n - 1), n <= 2 ? 220 : n <= 4 ? 180 : 156);
      const span = n <= 1 ? 0 : step * (n - 1);
      const x0 = (W - span) / 2;
      row.forEach((a, i) => {
        const cx = n === 1 ? W / 2 : x0 + i * step;
        pos.set(a.name, { x: cx, y: tierY[t], w: boxW, h: boxH, area: a });
      });
    });

    const edges = filteredEdges();
    const maxCnt = Math.max(1, ...A.area_edges.map((e) => e.count));
    const selKey = state.from && state.to ? `${state.from}->${state.to}` : "";

    let svg = `<svg class="arch-svg" viewBox="0 0 ${W} ${H}" role="img" aria-label="Top-level area dependency graph">` +
      `<defs>` +
      `<marker id="arch-arr" viewBox="0 0 10 8" refX="8.5" refY="4" markerWidth="6.5" markerHeight="6.5" orient="auto"><path d="M0,0.8 L9,4 L0,7.2 Z" fill="var(--axis)"/></marker>` +
      `<marker id="arch-arr-sel" viewBox="0 0 10 8" refX="8.5" refY="4" markerWidth="7.5" markerHeight="7.5" orient="auto"><path d="M0,0.8 L9,4 L0,7.2 Z" fill="var(--focus)"/></marker>` +
      `<marker id="arch-arr-leak" viewBox="0 0 10 8" refX="8.5" refY="4" markerWidth="7.5" markerHeight="7.5" orient="auto"><path d="M0,0.8 L9,4 L0,7.2 Z" fill="var(--arch-leak)"/></marker>` +
      `</defs>`;

    // Subtle tier band guides and labels (band top y-62, label baseline y-44, box top y-29 -> 15px clearance).
    [2, 1, 0].forEach((t) => {
      const y = tierY[t];
      const lbl = (A.tier_labels && A.tier_labels[t]) || `Tier ${t}`;
      svg += `<rect x="12" y="${y - 62}" width="${W - 24}" height="106" rx="10" class="arch-band"/>` +
        `<text x="24" y="${y - 44}" class="arch-band-lbl">${esc(lbl)}</text>`;
    });

    // Draw normal edges first, then selected/leak edges on top for crisp legibility.
    const ordered = edges.slice().sort((a, b) => {
      const ka = `${a.from}->${a.to}`, kb = `${b.from}->${b.to}`;
      const pa = (ka === selKey ? 3 : 0) + (a.is_upward_leak ? 2 : 0);
      const pb = (kb === selKey ? 3 : 0) + (b.is_upward_leak ? 2 : 0);
      return pa - pb || a.count - b.count;
    });

    ordered.forEach((e) => {
      const p1 = pos.get(e.from), p2 = pos.get(e.to);
      if (!p1 || !p2) return;
      const k = `${e.from}->${e.to}`;
      const isSel = k === selKey;
      const isLeak = e.is_upward_leak;
      const revExists = edgeByPair.has(`${e.to}->${e.from}`);
      const sameTier = p1.y === p2.y;
      const goingDown = p2.y > p1.y;

      let sx = p1.x, sy = p1.y, tx = p2.x, ty = p2.y;
      let cx1, cy1, cx2, cy2;

      if (sameTier) {
        const dir = p2.x >= p1.x ? 1 : -1;
        const arcSign = dir > 0 ? -1 : 1;
        const dist = Math.abs(p2.x - p1.x);
        const lift = Math.min(54, 24 + dist * 0.08);
        sx = p1.x + dir * (boxW * 0.24);
        tx = p2.x - dir * (boxW * 0.24);
        sy = p1.y + arcSign * (boxH / 2);
        ty = p2.y + arcSign * (boxH / 2);
        cx1 = sx + dir * dist * 0.22;
        cy1 = sy + arcSign * lift;
        cx2 = tx - dir * dist * 0.22;
        cy2 = ty + arcSign * lift;
      } else {
        const sign = goingDown ? 1 : -1;
        const offset = revExists ? (goingDown ? -14 : 18) : 0;
        sx = p1.x + offset;
        sy = p1.y + sign * (boxH / 2);
        tx = p2.x + offset;
        ty = p2.y - sign * (boxH / 2);
        const dy = Math.abs(ty - sy);
        const curveX = isLeak ? (tx >= sx ? 42 : -42) : offset * 1.4;
        cx1 = sx + curveX;
        cy1 = sy + sign * dy * 0.44;
        cx2 = tx + curveX;
        cy2 = ty - sign * dy * 0.44;
      }

      const weight = 1.1 + 3.4 * (Math.log10(e.count + 1) / Math.log10(maxCnt + 1));
      const stroke = isSel ? "var(--focus)" : (isLeak ? "var(--arch-leak)" : areaColor(e.from));
      const marker = isSel ? "url(#arch-arr-sel)" : (isLeak ? "url(#arch-arr-leak)" : "url(#arch-arr)");
      const cls = "arch-edge" + (isLeak ? " is-leak" : "") + (isSel ? " is-sel" : "") +
        (selKey && !isSel ? " is-dim" : "");
      const d = `M ${sx.toFixed(1)} ${sy.toFixed(1)} C ${cx1.toFixed(1)} ${cy1.toFixed(1)}, ${cx2.toFixed(1)} ${cy2.toFixed(1)}, ${tx.toFixed(1)} ${ty.toFixed(1)}`;

      svg += `<g class="${cls}" data-from="${esc(e.from)}" data-to="${esc(e.to)}" tabindex="0" role="button" aria-label="${esc(e.from)} imports ${esc(e.to)}: ${int(e.count)} edges">` +
        `<path d="${d}" class="arch-edge-hit" fill="none" stroke="transparent" stroke-width="12"/>` +
        `<path d="${d}" class="arch-edge-vis" fill="none" stroke="${stroke}" stroke-width="${(isSel ? weight + 1.2 : weight).toFixed(2)}" ` +
        (isLeak ? `stroke-dasharray="6 3" ` : "") +
        `marker-end="${marker}"/>` +
        `</g>`;
    });

    // Draw area nodes.
    A.areas.forEach((a) => {
      const p = pos.get(a.name);
      if (!p) return;
      const isFocused = state.focusArea === a.name;
      const isEndpoint = state.from === a.name || state.to === a.name;
      const cls = "arch-node" + (isFocused ? " is-focused" : "") + (isEndpoint ? " is-endpoint" : "");
      const x = p.x - p.w / 2, y = p.y - p.h / 2;
      const leakBadge = a.name === "Foundations" && S.upward_leak_count > 0
        ? `<rect x="${(x + p.w - 46).toFixed(1)}" y="${(y - 9).toFixed(1)}" width="44" height="17" rx="8" fill="var(--arch-leak)"/>` +
          `<text x="${(x + p.w - 24).toFixed(1)}" y="${(y + 3).toFixed(1)}" text-anchor="middle" class="arch-node-badge">${int(S.upward_leak_count)}↑</text>`
        : "";
      svg += `<g class="${cls}" data-area="${esc(a.name)}" tabindex="0" role="button" aria-label="${esc(a.name)}: ${int(a.modules)} modules">` +
        `<rect x="${x.toFixed(1)}" y="${y.toFixed(1)}" width="${p.w}" height="${p.h}" rx="9" class="arch-node-box"/>` +
        `<rect x="${x.toFixed(1)}" y="${y.toFixed(1)}" width="5" height="${p.h}" rx="2.5" fill="${areaColor(a.name)}"/>` +
        `<text x="${(x + 13).toFixed(1)}" y="${(y + 21).toFixed(1)}" class="arch-node-name">${esc(a.name)}</text>` +
        `<text x="${(x + 13).toFixed(1)}" y="${(y + 37).toFixed(1)}" class="arch-node-meta">${int(a.modules)} mods · ${human(a.code)}</text>` +
        `<text x="${(x + 13).toFixed(1)}" y="${(y + 50).toFixed(1)}" class="arch-node-meta2">↓${human(a.out_cross_edges)} out · ↑${human(a.in_cross_edges)} in</text>` +
        leakBadge +
        `</g>`;
    });

    svg += `</svg>`;
    dagWrap.innerHTML = svg +
      `<div class="arch-legend">` +
      `<span><span class="arch-leg-swatch" style="background:var(--axis)"></span>Directed cross-area import (<code>A → B</code> means modules in <code>A</code> import <code>B</code>)</span>` +
      `<span><span class="arch-leg-swatch is-leak"></span>Upward leak (<code>Foundations → Downstream</code>, ratcheted by <code>check_foundations_layering.py</code>)</span>` +
      `<span class="muted">Click any area to focus its edges, or click any arrow to inspect its bridge modules.</span>` +
      `</div>`;

    dagWrap.querySelectorAll(".arch-node").forEach((g) => {
      const nm = g.dataset.area;
      const a = areaByName.get(nm);
      g.addEventListener("mousemove", (ev) => {
        showTip(
          `<div class="t">${key(nm)}${esc(nm)}</div>` +
          `${int(a.modules)} modules · ${human(a.code)} LOC · ${int(a.theorems)} theorems<br>` +
          `Cross-area: <b>${int(a.out_cross_edges)}</b> outgoing · <b>${int(a.in_cross_edges)}</b> incoming<br>` +
          `Monoliths: <b>${int(a.monoliths_gt_2000)}</b> >2K · <b>${int(a.monoliths_ge_1500)}</b> ≥1.5K`,
          ev.clientX, ev.clientY
        );
      });
      g.addEventListener("mouseleave", hideTip);
      const activate = () => {
        state.focusArea = state.focusArea === nm ? "" : nm;
        state.from = "";
        state.to = "";
        syncHash();
        renderDagArea();
      };
      g.onclick = activate;
      g.onkeydown = (ev) => { if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); activate(); } };
    });

    dagWrap.querySelectorAll(".arch-edge").forEach((g) => {
      const fr = g.dataset.from, to = g.dataset.to;
      const e = edgeByPair.get(`${fr}->${to}`);
      g.addEventListener("mousemove", (ev) => {
        const leakTag = e.is_upward_leak ? ` <span class="arch-pill-leak">UPWARD LEAK</span>` : "";
        showTip(
          `<div class="t">${key(fr)}${esc(fr)} → ${key(to)}${esc(to)}${leakTag}</div>` +
          `<b>${int(e.count)}</b> import edges · ${int(e.src_modules)} source → ${int(e.dst_modules)} target modules<br>` +
          `<span class="muted">Click to inspect top bridge modules</span>`,
          ev.clientX, ev.clientY
        );
      });
      g.addEventListener("mouseleave", hideTip);
      const activate = () => {
        if (state.from === fr && state.to === to) {
          state.from = "";
          state.to = "";
        } else {
          state.from = fr;
          state.to = to;
        }
        syncHash();
        renderDagArea();
      };
      g.onclick = activate;
      g.onkeydown = (ev) => { if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); activate(); } };
    });
  }

  function renderMatrix() {
    const names = A.areas.map((a) => a.name);
    const maxCnt = Math.max(1, ...A.area_edges.map((e) => e.count));
    const selKey = state.from && state.to ? `${state.from}->${state.to}` : "";
    const activeEdges = filteredEdges();
    const allowed = new Set(activeEdges.map((e) => `${e.from}->${e.to}`));
    const hasFilter = state.edgeFilter !== "all" || Boolean(state.focusArea);
    let html = `<div class="arch-matrix-wrap"><table class="arch-matrix"><thead><tr><th>From \\ To</th>`;
    names.forEach((n) => {
      html += `<th title="${esc(n)}"><span class="arch-m-hdr">${key(n)}${esc(n.slice(0, 6))}</span></th>`;
    });
    html += `</tr></thead><tbody>`;
    names.forEach((fr) => {
      html += `<tr><th>${key(fr)}${esc(fr)}</th>`;
      names.forEach((to) => {
        if (fr === to) {
          const a = areaByName.get(fr);
          html += `<td class="is-diag num" title="${esc(fr)} internal imports: ${int(a.internal_edges)}">${human(a.internal_edges)}</td>`;
          return;
        }
        const pairKey = `${fr}->${to}`;
        const e = edgeByPair.get(pairKey);
        if (!e) {
          html += `<td class="is-zero">·</td>`;
          return;
        }
        const alpha = (0.14 + 0.56 * (Math.log10(e.count + 1) / Math.log10(maxCnt + 1))).toFixed(2);
        const isSel = pairKey === selKey;
        const isDim = hasFilter && !allowed.has(pairKey);
        const bg = e.is_upward_leak
          ? `color-mix(in srgb, var(--arch-leak) ${Math.round(alpha * 70)}%, var(--surface))`
          : `color-mix(in srgb, ${areaColor(to)} ${Math.round(alpha * 60)}%, var(--surface))`;
        html += `<td class="arch-m-cell num${e.is_upward_leak ? " is-leak" : ""}${isSel ? " is-sel" : ""}${isDim ? " is-dim" : ""}" ` +
          `style="background:${bg}" data-from="${esc(fr)}" data-to="${esc(to)}" ` +
          `title="${esc(fr)} → ${esc(to)}: ${int(e.count)} imports (${int(e.src_modules)} → ${int(e.dst_modules)} modules)">` +
          `<button type="button" class="arch-m-btn">${int(e.count)}</button></td>`;
      });
      html += `</tr>`;
    });
    const filterNote = hasFilter
      ? ` Highlighting <b>${int(activeEdges.length)}</b> of ${int(A.area_edges.length)} pairs matching the active filter (dimmed cells are filtered out).`
      : "";
    html += `</tbody></table></div>` +
      `<p class="small muted" style="margin:8px 0 0">Row imports column. Diagonal shows intra-area imports; crimson-bordered cells mark <code>Foundations → Downstream</code> upward leaks. Click any off-diagonal cell to inspect its bridge modules.${filterNote}</p>`;
    dagWrap.innerHTML = html;

    dagWrap.querySelectorAll(".arch-m-cell").forEach((td) => {
      td.querySelector("button").onclick = () => {
        state.from = td.dataset.from;
        state.to = td.dataset.to;
        syncHash();
        renderDagArea();
      };
    });
  }

  function renderBridgePanel() {
    const sel = state.from && state.to ? edgeByPair.get(`${state.from}->${state.to}`) : null;
    if (sel) {
      const leakBanner = sel.is_upward_leak
        ? `<div class="arch-leak-banner"><strong>Upward layering leak:</strong> <code>Foundations</code> imports downstream <code>${esc(sel.to)}</code>. New reverse imports are blocked by <code>scripts/check_foundations_layering.py</code>.</div>`
        : "";
      const leakRows = sel.is_upward_leak
        ? A.upward_leaks.filter((r) => r.dst_area === sel.to)
        : [];
      const leakList = leakRows.length
        ? `<div class="section-title">Exact reverse-layering imports (${int(leakRows.length)})</div>` +
          `<div class="arch-bridge-list">` +
          leakRows.slice(0, 20).map((r) =>
            `<div class="arch-bridge-row"><span>${modLink(r.src)} → ${modLink(r.dst)}</span>` +
            `${srcLink(r.src_path, r.line, `L${r.line}`)}</div>`
          ).join("") +
          (leakRows.length > 20
            ? `<button type="button" class="bk-clear-btn" id="arch-open-leaks">View all ${int(leakRows.length)} leaks in explorer →</button>`
            : "") +
          `</div>`
        : "";

      bridgePanel.innerHTML =
        `<div class="arch-bp-head">` +
        `<h3>${key(sel.from)}${esc(sel.from)} → ${key(sel.to)}${esc(sel.to)}</h3>` +
        `<span class="small num muted"><b>${int(sel.count)}</b> import edges · ${int(sel.src_modules)} source → ${int(sel.dst_modules)} target mods</span>` +
        `</div>` +
        leakBanner +
        `<div class="arch-bp-cols">` +
        `<div><div class="section-title">Most-imported targets in ${esc(sel.to)}</div>` +
        `<div class="arch-bridge-list">` +
        sel.top_targets.map((t) =>
          `<div class="arch-bridge-row"><span>${modLink(t.short)}</span>` +
          `<span class="small num muted" title="Importers from ${esc(sel.from)} / total transitive reach"><b>${int(t.importers)}</b> · reach ${human(t.reach)}</span></div>`
        ).join("") +
        `</div></div>` +
        `<div><div class="section-title">Top consumers in ${esc(sel.from)}</div>` +
        `<div class="arch-bridge-list">` +
        sel.top_sources.map((s) =>
          `<div class="arch-bridge-row"><span>${modLink(s.short)}</span>` +
          `<span class="small num muted"><b>${int(s.imports)}</b> imports · ${int(s.lines)}L</span></div>`
        ).join("") +
        `</div></div>` +
        `</div>` +
        leakList;

      const openLeaks = document.getElementById("arch-open-leaks");
      if (openLeaks) {
        openLeaks.onclick = () => {
          state.tab = "leaks";
          state.area = sel.to;
          syncHash();
          renderExplorer();
          document.getElementById("arch-explorer-section").scrollIntoView({ behavior: "smooth" });
        };
      }
      return;
    }

    if (state.focusArea) {
      const a = areaByName.get(state.focusArea);
      const outE = A.area_edges.filter((e) => e.from === state.focusArea).slice(0, 8);
      const inE = A.area_edges.filter((e) => e.to === state.focusArea).slice(0, 8);
      bridgePanel.innerHTML =
        `<div class="arch-bp-head">` +
        `<h3>${key(a.name)}${esc(a.name)}</h3>` +
        `<span class="small num muted">${int(a.modules)} modules · ${human(a.code)} LOC · max reach ${human(a.max_reach)}</span>` +
        `</div>` +
        `<div class="arch-bp-cols">` +
        `<div><div class="section-title">Imports from other areas (${int(a.out_cross_edges)})</div>` +
        `<div class="arch-bridge-list">` +
        (outE.length ? outE.map((e) =>
          `<button type="button" class="arch-bridge-btn${e.is_upward_leak ? " is-leak" : ""}" data-from="${esc(e.from)}" data-to="${esc(e.to)}">` +
          `<span>${key(e.to)}${esc(e.to)}${e.is_upward_leak ? " ↑leak" : ""}</span>` +
          `<span class="small num muted"><b>${int(e.count)}</b> edges (${int(e.dst_modules)} targets)</span></button>`
        ).join("") : `<p class="small muted">No outgoing cross-area imports.</p>`) +
        `</div></div>` +
        `<div><div class="section-title">Imported by other areas (${int(a.in_cross_edges)})</div>` +
        `<div class="arch-bridge-list">` +
        (inE.length ? inE.map((e) =>
          `<button type="button" class="arch-bridge-btn${e.is_upward_leak ? " is-leak" : ""}" data-from="${esc(e.from)}" data-to="${esc(e.to)}">` +
          `<span>${key(e.from)}${esc(e.from)}${e.is_upward_leak ? " ↑leak" : ""}</span>` +
          `<span class="small num muted"><b>${int(e.count)}</b> edges (${int(e.src_modules)} consumers)</span></button>`
        ).join("") : `<p class="small muted">No incoming cross-area imports.</p>`) +
        `</div></div>` +
        `</div>`;
      bridgePanel.querySelectorAll(".arch-bridge-btn").forEach((b) => {
        b.onclick = () => {
          state.from = b.dataset.from;
          state.to = b.dataset.to;
          syncHash();
          renderDagArea();
        };
      });
      return;
    }

    // Default overview: top cross-area bridges + upward-leak quick jumps.
    const topBridges = A.area_edges.slice(0, 8);
    const leakEdges = A.area_edges.filter((e) => e.is_upward_leak);
    bridgePanel.innerHTML =
      `<div class="arch-bp-head">` +
      `<h3>Cross-domain bridge inspector</h3>` +
      `<span class="small muted">Select any edge or area in the graph above, or pick a major bridge below</span>` +
      `</div>` +
      `<div class="arch-bp-cols">` +
      `<div><div class="section-title">Heaviest cross-area bridges</div>` +
      `<div class="arch-bridge-list">` +
      topBridges.map((e) =>
        `<button type="button" class="arch-bridge-btn" data-from="${esc(e.from)}" data-to="${esc(e.to)}">` +
        `<span>${key(e.from)}${esc(e.from)} → ${key(e.to)}${esc(e.to)}</span>` +
        `<span class="small num muted"><b>${int(e.count)}</b> edges</span></button>`
      ).join("") +
      `</div></div>` +
      `<div><div class="section-title">Foundations upward-leak edges (${int(S.upward_leak_count)} imports)</div>` +
      `<div class="arch-bridge-list">` +
      (leakEdges.length ? leakEdges.map((e) =>
        `<button type="button" class="arch-bridge-btn is-leak" data-from="${esc(e.from)}" data-to="${esc(e.to)}">` +
        `<span>${key(e.from)}${esc(e.from)} → ${key(e.to)}${esc(e.to)}</span>` +
        `<span class="small num"><b>${int(e.count)}</b> leaks (${int(e.src_modules)} files)</span></button>`
      ).join("") : `<p class="small muted">Zero Foundations → Downstream upward leaks.</p>`) +
      `</div></div>` +
      `</div>`;
    bridgePanel.querySelectorAll(".arch-bridge-btn").forEach((b) => {
      b.onclick = () => {
        state.from = b.dataset.from;
        state.to = b.dataset.to;
        syncHash();
        renderDagArea();
      };
    });
  }

  function renderDagArea() {
    renderDagControls();
    if (state.view === "matrix") renderMatrix();
    else renderLayeredDag();
    renderBridgePanel();
  }

  // ---- 3. Monolith Burn-Down Curve & #18835/#18890 Campaign Progress ------------------------
  const burnRoot = document.getElementById("arch-burndown-body");

  function renderBurndown() {
    const full = A.burndown || [];
    const sliceN = state.burnWindow === "14" ? 14 : (state.burnWindow === "30" ? 30 : full.length);
    const series = full.slice(-Math.max(1, sliceN));

    const winBtns = `<div class="controls" style="margin-bottom:10px">` +
      `<div class="seg" id="arch-burn-win" role="group" aria-label="Burn-down window">` +
      `<button type="button" data-win="14" aria-pressed="${state.burnWindow === "14"}">Last 14 days</button>` +
      `<button type="button" data-win="30" aria-pressed="${state.burnWindow === "30"}">Last 30 days</button>` +
      `<button type="button" data-win="all" aria-pressed="${state.burnWindow === "all"}">All history (${int(full.length)}d)</button>` +
      `</div></div>`;

    let chartHtml = `<p class="small muted">Not enough history snapshots to plot a curve.</p>`;
    if (series.length >= 2) {
      const W = 540, H = 200, padL = 42, padR = 16, padT = 16, padB = 26;
      const pw = W - padL - padR, ph = H - padT - padB;
      const maxY = Math.max(1, ...series.map((r) => Math.max(r.ge_1500, r.gt_2000)));
      const x = (i) => padL + (i / (series.length - 1)) * pw;
      const y = (v) => padT + ph - (v / maxY) * ph;
      const pts15 = series.map((r, i) => `${x(i).toFixed(1)},${y(r.ge_1500).toFixed(1)}`).join(" ");
      const pts20 = series.map((r, i) => `${x(i).toFixed(1)},${y(r.gt_2000).toFixed(1)}`).join(" ");
      const area20 = `${x(0).toFixed(1)},${(padT + ph).toFixed(1)} ${pts20} ${x(series.length - 1).toFixed(1)},${(padT + ph).toFixed(1)}`;
      const ticks = [0, Math.round(maxY / 2), maxY];
      const grid = ticks.map((tv) =>
        `<line x1="${padL}" x2="${W - padR}" y1="${y(tv).toFixed(1)}" y2="${y(tv).toFixed(1)}" stroke="var(--line)" stroke-dasharray="2 3"/>` +
        `<text x="${padL - 6}" y="${(y(tv) + 4).toFixed(1)}" text-anchor="end" class="arch-axis-lbl">${int(tv)}</text>`
      ).join("");
      const firstD = series[0].date, midD = series[Math.floor(series.length / 2)].date, lastD = series[series.length - 1].date;
      chartHtml =
        `<svg class="arch-burn-svg" id="arch-burn-svg" viewBox="0 0 ${W} ${H}" role="img" aria-label="Daily monolith burn-down curve">` +
        grid +
        `<polygon points="${area20}" fill="var(--arch-leak)" opacity="0.14"/>` +
        `<polyline points="${pts15}" fill="none" stroke="var(--s3)" stroke-width="2" stroke-linejoin="round"/>` +
        `<polyline points="${pts20}" fill="none" stroke="var(--arch-leak)" stroke-width="2.4" stroke-linejoin="round"/>` +
        `<line class="arch-hair" y1="${padT}" y2="${padT + ph}" stroke="var(--axis)" visibility="hidden"/>` +
        `<text x="${padL}" y="${H - 6}" class="arch-axis-lbl">${esc(date(firstD))}</text>` +
        `<text x="${(padL + pw / 2).toFixed(1)}" y="${H - 6}" text-anchor="middle" class="arch-axis-lbl">${esc(date(midD))}</text>` +
        `<text x="${W - padR}" y="${H - 6}" text-anchor="end" class="arch-axis-lbl">${esc(date(lastD))}</text>` +
        `</svg>` +
        `<div class="arch-legend" style="margin-top:6px">` +
        `<span><span class="arch-leg-swatch" style="background:var(--arch-leak)"></span>Over cap (<code>&gt; 2,000L</code>): <b>${int(series[series.length - 1].gt_2000)}</b> (start: ${int(series[0].gt_2000)})</span>` +
        `<span><span class="arch-leg-swatch" style="background:var(--s3)"></span>Near cap (<code>≥ 1,500L</code>): <b>${int(series[series.length - 1].ge_1500)}</b> (start: ${int(series[0].ge_1500)})</span>` +
        `</div>`;
    }

    let campHtml = `<p class="small muted">Baseline <code>${esc(CAMP.baseline_sha || "913c03fc6f")}</code> is not present in this checkout's git history.</p>`;
    if (CAMP.available) {
      const lk = CAMP.linked;
      const rf = CAMP.repo_refactor;
      const bars = (CAMP.checkpoints || []).map((cp) => {
        const pct = Math.max(0, Math.min(100, (100 * Math.max(0, lk.proof_saved)) / cp.target));
        return `<div class="arch-cp-row">` +
          `<div class="arch-cp-head"><span><b>${esc(cp.label)}</b> <span class="small muted">(${esc(cp.note)})</span></span>` +
          `<span class="small num"><b>${int(lk.proof_saved)}</b> / ${int(cp.target)} (${pct.toFixed(1)}%)</span></div>` +
          `<div class="arch-cp-bar"><span style="width:${pct.toFixed(2)}%"></span></div>` +
          `</div>`;
      }).join("");
      const recent = (CAMP.linked_commits.length ? CAMP.linked_commits : CAMP.top_refactor_commits).slice(0, 6);
      const recentTitle = CAMP.linked_commits.length
        ? `Linked #18835/#18890 commits (${int(lk.commits)})`
        : `Top repo-wide refactor proof-savers (${int(rf.commits)} commits)`;
      const recentHtml = recent.length
        ? `<div class="section-title" style="margin-top:12px">${esc(recentTitle)}</div>` +
          `<div class="arch-bridge-list">` +
          recent.map((c) => {
            const label = c.pr
              ? (meta.repoUrl
                  ? `<a href="${esc(pr(c.pr))}" target="_blank" rel="noopener">#${int(c.pr)}</a>`
                  : `<code>#${int(c.pr)}</code>`)
              : `<code>${esc(c.sha)}</code>`;
            return `<div class="arch-bridge-row">` +
              `<span class="small">${label} ${key(c.area)}${esc(c.subject.slice(0, 68))}</span>` +
              `<span class="small num muted"><b>${signed(-c.proof_saved, int)}L</b></span>` +
              `</div>`;
          }).join("") +
          `</div>`
        : "";
      campHtml =
        `<div class="arch-camp-stats">` +
        `<div><div class="small muted">Linked #18835 / #18890</div><div class="num" style="font-size:18px;font-weight:650">${signed(-lk.proof_saved, int)} proof lines</div>` +
        `<div class="small muted">${int(lk.commits)} commits · Δ&gt;2K: <b>${signed(lk.gt_2000_delta, int)}</b></div></div>` +
        `<div><div class="small muted">Repo-wide <code>refactor…</code> context</div><div class="num" style="font-size:18px;font-weight:650">${signed(-rf.proof_saved, int)} proof lines</div>` +
        `<div class="small muted">${int(rf.commits)} commits · Δ&gt;2K: <b>${signed(rf.gt_2000_delta, int)}</b></div></div>` +
        `</div>` +
        `<p class="small muted" style="margin:6px 0 8px">Checkpoints credit only verified <code>#18835</code>/<code>#18890</code>-linked commits since baseline <code>${esc(CAMP.baseline_sha)}</code>; repo-wide refactors are shown separately as context.</p>` +
        bars + recentHtml;
    }

    burnRoot.innerHTML =
      `<div class="arch-burn-grid">` +
      `<div><div class="section-title">Monolith burn-down curve (UTC daily)</div>${winBtns}${chartHtml}</div>` +
      `<div><div class="section-title">#18835 / #18890 progress vs. refactor context</div>${campHtml}</div>` +
      `</div>`;

    burnRoot.querySelectorAll("#arch-burn-win button").forEach((b) => {
      b.onclick = () => {
        state.burnWindow = b.dataset.win;
        syncHash();
        renderBurndown();
      };
    });

    const svgEl = document.getElementById("arch-burn-svg");
    if (svgEl && series.length >= 2) {
      const hair = svgEl.querySelector(".arch-hair");
      const padL = 42, padR = 16, W = 540, pw = W - padL - padR;
      svgEl.addEventListener("mousemove", (ev) => {
        const rect = svgEl.getBoundingClientRect();
        const frac = Math.max(0, Math.min(1, ((ev.clientX - rect.left) / rect.width * W - padL) / pw));
        const idx = Math.round(frac * (series.length - 1));
        const row = series[idx];
        const cx = padL + (idx / (series.length - 1)) * pw;
        hair.setAttribute("x1", cx.toFixed(1));
        hair.setAttribute("x2", cx.toFixed(1));
        hair.setAttribute("visibility", "visible");
        showTip(
          `<div class="t">${esc(date(row.date))}</div>` +
          `&gt; 2,000L over-cap: <b>${int(row.gt_2000)}</b><br>` +
          `≥ 1,500L near-cap: <b>${int(row.ge_1500)}</b><br>` +
          `Max module: <b>${int(row.max_lines)}L</b> · ${int(row.modules)} modules`,
          ev.clientX, ev.clientY
        );
      });
      svgEl.addEventListener("mouseleave", () => {
        hair.setAttribute("visibility", "hidden");
        hideTip();
      });
    }
  }

  // ---- 4. Hub / Bridge / Fan-Out / Leak / Monolith Explorer ---------------------------------
  const tabBar = document.getElementById("arch-tabs");
  const areaSel = document.getElementById("arch-area");
  const qInput = document.getElementById("arch-q");
  const countEl = document.getElementById("arch-count");
  const tableEl = document.getElementById("arch-table");

  const TABS = [
    ["hubs", `Top hubs (${int(A.top_hubs.length)})`],
    ["bridges", `Cross-area bridges (${int(A.top_cross_bridges.length)})`],
    ["fanout", `Fan-out integrators (${int(A.top_fan_out.length)})`],
    ["leaks", `Upward leaks (${int(A.upward_leaks.length)})`],
    ["monoliths", `Monoliths ≥1.5K (${int(A.monoliths.length)})`],
  ];

  function initExplorerControls() {
    areaSel.innerHTML = `<option value="">All areas</option>` +
      A.areas.map((a) => `<option value="${esc(a.name)}">${esc(a.name)} (${int(a.modules)})</option>`).join("");
    areaSel.value = state.area;
    qInput.value = state.q;
    areaSel.onchange = () => { state.area = areaSel.value; syncHash(); renderExplorer(); };
    qInput.oninput = () => { state.q = qInput.value; syncHash(); renderExplorer(); };
  }

  function tierPill(tier) {
    if (tier === "critical") return `<span class="arch-pill arch-pill-crit">≥1,000</span>`;
    if (tier === "high") return `<span class="arch-pill arch-pill-high">≥500</span>`;
    if (tier === "moderate") return `<span class="arch-pill arch-pill-mod">≥100</span>`;
    return `<span class="small muted">—</span>`;
  }

  function renderExplorer() {
    tabBar.innerHTML = TABS.map(([id, lbl]) =>
      `<button type="button" data-tab="${id}" aria-pressed="${state.tab === id}">${esc(lbl)}</button>`
    ).join("");
    tabBar.querySelectorAll("button").forEach((b) => {
      b.onclick = () => {
        state.tab = b.dataset.tab;
        state.sortCol = "";
        state.sortDir = -1;
        syncHash();
        renderExplorer();
      };
    });
    areaSel.value = state.area;

    const q = state.q.trim().toLowerCase();
    const areaFilter = state.area;

    if (state.tab === "leaks") {
      let rows = A.upward_leaks.filter((r) => {
        if (areaFilter && r.dst_area !== areaFilter && areaFilter !== "Foundations") return false;
        if (q && !(r.src.toLowerCase().includes(q) || r.dst.toLowerCase().includes(q) || r.dst_area.toLowerCase().includes(q))) return false;
        return true;
      });
      if (state.sortCol) {
        const col = state.sortCol, dir = state.sortDir;
        rows = rows.slice().sort((a, b) => {
          const va = a[col], vb = b[col];
          if (typeof va === "string") return dir * va.localeCompare(vb);
          return dir * ((va || 0) - (vb || 0));
        });
      }
      countEl.textContent = `Showing ${int(rows.length)} of ${int(A.upward_leaks.length)} Foundations → Downstream reverse imports`;
      if (!rows.length) {
        tableEl.innerHTML = `<p class="small muted">No matching Foundations upward leaks.</p>`;
        return;
      }
      const leakCols = [
        ["src", "Foundations module"],
        ["dst_area", "Target area"],
        ["dst", "Imported downstream module"],
        ["line", "Source line"],
      ];
      const leakHead = leakCols.map(([k, lbl]) => {
        const arrow = state.sortCol === k ? (state.sortDir < 0 ? " ↓" : " ↑") : "";
        return `<th><button type="button" class="arch-sort" data-col="${k}">${esc(lbl)}${arrow}</button></th>`;
      }).join("");
      tableEl.innerHTML = `<table class="arch-tbl"><thead><tr>${leakHead}</tr></thead><tbody>` +
        rows.map((r) =>
          `<tr><td>${modLink(r.src)}</td>` +
          `<td>${key(r.dst_area)}${esc(r.dst_area)}</td>` +
          `<td>${modLink(r.dst)}</td>` +
          `<td>${srcLink(r.src_path, r.line, `L${r.line}`)}</td></tr>`
        ).join("") +
        `</tbody></table>`;
      tableEl.querySelectorAll(".arch-sort").forEach((b) => {
        b.onclick = () => {
          const col = b.dataset.col;
          if (state.sortCol === col) state.sortDir = -state.sortDir;
          else { state.sortCol = col; state.sortDir = col === "line" ? -1 : 1; }
          renderExplorer();
        };
      });
      return;
    }

    const sourceRows = state.tab === "hubs" ? A.top_hubs
      : state.tab === "bridges" ? A.top_cross_bridges
      : state.tab === "fanout" ? A.top_fan_out
      : A.monoliths;

    let rows = sourceRows.filter((r) => {
      if (areaFilter && r.area !== areaFilter) return false;
      if (q && !(r.short.toLowerCase().includes(q) || r.subarea.toLowerCase().includes(q) || r.area.toLowerCase().includes(q))) return false;
      return true;
    });

    const cols = state.tab === "bridges"
      ? [
          ["short", "Module"],
          ["area", "Area"],
          ["cross_area_in", "Importing areas"],
          ["cross_in_edges", "Cross-area imports"],
          ["reach", "Transitive reach"],
          ["fan_in", "Direct fan-in"],
        ]
      : state.tab === "fanout"
      ? [
          ["short", "Module"],
          ["area", "Area"],
          ["fan_out", "Direct fan-out"],
          ["cross_area_out", "Target areas"],
          ["lines", "Lines"],
          ["reach", "Reach"],
        ]
      : state.tab === "monoliths"
      ? [
          ["short", "Module"],
          ["area", "Area"],
          ["lines", "Total lines"],
          ["code", "Code lines"],
          ["theorems", "Theorems"],
          ["reach", "Reach"],
        ]
      : [
          ["short", "Module"],
          ["area", "Area"],
          ["reach", "Transitive reach"],
          ["fan_in", "Direct fan-in"],
          ["fan_out", "Fan-out"],
          ["cross_area_in", "Ext. areas"],
          ["lines", "Lines"],
        ];

    if (state.sortCol) {
      const col = state.sortCol, dir = state.sortDir;
      rows = rows.slice().sort((a, b) => {
        const va = a[col], vb = b[col];
        if (typeof va === "string") return dir * va.localeCompare(vb);
        return dir * ((va || 0) - (vb || 0));
      });
    }

    countEl.textContent = `Showing ${int(rows.length)} of ${int(sourceRows.length)} modules`;
    if (!rows.length) {
      tableEl.innerHTML = `<p class="small muted">No modules match the active filters.</p>`;
      return;
    }

    const headHtml = cols.map(([k, lbl]) => {
      const arrow = state.sortCol === k ? (state.sortDir < 0 ? " ↓" : " ↑") : "";
      return `<th><button type="button" class="arch-sort" data-col="${k}">${esc(lbl)}${arrow}</button></th>`;
    }).join("") + `<th>Source</th>`;

    const bodyHtml = rows.map((r) => {
      const cells = cols.map(([k]) => {
        if (k === "short") {
          const badge = state.tab === "monoliths" && r.over_cap
            ? ` <span class="arch-pill arch-pill-crit">&gt;2,000L</span>`
            : state.tab === "hubs" && (r.hub_tier === "critical" || r.hub_tier === "high")
            ? ` ${tierPill(r.hub_tier)}`
            : "";
          return `<td>${modLink(r.short)}${badge}</td>`;
        }
        if (k === "area") return `<td>${key(r.area)}${esc(r.area)}</td>`;
        if (k === "cross_area_in" && state.tab === "bridges") {
          const dots = (r.in_areas || []).map((a) => `<span title="${esc(a)}">${key(a)}</span>`).join("");
          return `<td class="num"><b>${int(r.cross_area_in)}</b> ${dots}</td>`;
        }
        if (k === "cross_area_out" && state.tab === "fanout") {
          const dots = (r.out_areas || []).map((a) => `<span title="${esc(a)}">${key(a)}</span>`).join("");
          return `<td class="num"><b>${int(r.cross_area_out)}</b> ${dots}</td>`;
        }
        return `<td class="num">${int(r[k] || 0)}</td>`;
      }).join("");
      return `<tr>${cells}<td>${srcLink(r.path, null, "src")}</td></tr>`;
    }).join("");

    tableEl.innerHTML = `<table class="arch-tbl"><thead><tr>${headHtml}</tr></thead><tbody>${bodyHtml}</tbody></table>`;
    tableEl.querySelectorAll(".arch-sort").forEach((b) => {
      b.onclick = () => {
        const col = b.dataset.col;
        if (state.sortCol === col) state.sortDir = -state.sortDir;
        else { state.sortCol = col; state.sortDir = col === "short" || col === "area" ? 1 : -1; }
        renderExplorer();
      };
    });
  }

  // ---- boot ---------------------------------------------------------------------------------
  loadHash();
  initExplorerControls();
  renderTiles();
  renderDagArea();
  renderBurndown();
  renderExplorer();
  window.addEventListener("hashchange", () => {
    loadHash();
    if (qInput.value !== state.q) qInput.value = state.q;
    renderDagArea();
    renderBurndown();
    renderExplorer();
  });
})();
