// Module explorer: docstring summaries, public headline theorems & definitions, inline SVG
// local import neighbourhood graph, clickable resting results, unused imports, guides & tests.
"use strict";
(() => {
  const { data, meta, int, human, esc, key, when } = V;
  V.header("Modules");
  const M = data.modules, F = {};
  M.fields.forEach((f, i) => { F[f] = i; });
  const rows = M.rows, N = rows.length;
  const GUIDES = M.guides || [];
  const MODELS = M.models || [];
  const RESTING_MODE = M.resting_mode || (M.lean ? "cone" : "none");
  const resultsArr = data.results || [];
  const resultsTitle = new Map(resultsArr.map((r) => [r[0], r[1]]));

  const byName = new Map(rows.map((r, i) => [r[F.name], i]));
  const importers = rows.map(() => []);
  M.imports.forEach((deps, i) => deps.forEach((d) => importers[d].push(i)));

  const expandDecl = (s) => (s.startsWith("~") ? "Cslib." + s.slice(1) : s);
  const KIND_LABEL = { t: "thm", d: "def", a: "abbrev", s: "struct", c: "class", i: "ind" };

  // Precompute lowercase search text per module (module name + docstring summary).
  const searchHay = rows.map((r) => {
    const doc = F.doc != null ? r[F.doc] : "";
    return `${r[F.name]} ${doc}`.toLowerCase();
  });

  const sorted = {};
  ["code", "reach", "commits", "theorems", "depth", "importers"].forEach((f) => {
    sorted[f] = rows.map((r) => r[F[f]]).sort((a, b) => a - b);
  });

  const cols = [
    ["name", "Module", false],
    ["code", "Code", true],
    ["theorems", "Theorems", true],
    ["reach", "Rebuilds", true],
    ["commits", "Commits", true],
  ];
  const state = { q: "", areas: new Set(), sort: "reach", desc: true, sel: null, showAllResting: false };

  // ---- controls --------------------------------------------------------------------------
  const q = document.getElementById("q"), sortSel = document.getElementById("sort");
  const chips = document.getElementById("areas");
  const areaModCount = new Map();
  rows.forEach((r) => areaModCount.set(r[F.area], (areaModCount.get(r[F.area]) || 0) + 1));

  meta.areas.forEach((a) => {
    const cnt = areaModCount.get(a) || 0;
    if (a === "Other" && cnt === 0) return;
    const b = document.createElement("button");
    b.type = "button";
    b.className = "chip";
    b.setAttribute("aria-pressed", "false");
    b.innerHTML = `${key(a)}${esc(a)} <span class="muted num" style="margin-left:4px">${int(cnt)}</span>`;
    b.onclick = () => {
      state.areas.has(a) ? state.areas.delete(a) : state.areas.add(a);
      b.setAttribute("aria-pressed", String(state.areas.has(a)));
      render(true);
    };
    b.dataset.area = a;
    chips.appendChild(b);
  });

  const sortOptions = [
    ["reach", "Most rebuilt by a change"],
    ["results_resting", "Most results resting on it"],
    ["code", "Largest (lines of code)"],
    ["theorems", "Most theorems"],
    ["commits", "Most changed"],
    ["depth", "Deepest in the import graph"],
    ["importers", "Most direct importers"],
    ["last", "Most recently changed"],
    ["first", "Newest"],
    ...(M.lean ? [
      ["unused", "Most unused definitions"],
      ["unused_imports", "Candidate unused imports"],
    ] : []),
    ["name", "Name (A–Z)"],
  ];
  sortSel.innerHTML = sortOptions.map(([v, l]) => `<option value="${v}">${esc(l)}</option>`).join("");
  q.oninput = () => { state.q = q.value.trim().toLowerCase(); render(true); };
  sortSel.onchange = () => { state.sort = sortSel.value; state.desc = state.sort !== "name"; render(true); };

  function pushHash() {
    V.setHash({
      m: state.sel != null && rows[state.sel] ? rows[state.sel][F.name] : "",
      q: state.q,
      area: [...state.areas].join(","),
      sort: state.sort === "reach" ? "" : state.sort,
      dir: (state.sort === "name" ? !state.desc : state.desc) ? "" : (state.desc ? "desc" : "asc"),
    });
  }

  // ---- list -------------------------------------------------------------------------------
  const listEl = document.getElementById("list"), countEl = document.getElementById("count");
  function value(r, f) {
    if (f === "unused") return r[F.unused].length;
    if (f === "unused_imports") return F.unused_imports != null ? r[F.unused_imports].length : 0;
    return r[F[f]] ?? 0;
  }
  function matches(i) {
    const r = rows[i];
    if (state.areas.size && !state.areas.has(r[F.area])) return false;
    if (!state.q) return true;
    const hay = searchHay[i];
    return state.q.split(/\s+/).every((t) => hay.includes(t));
  }

  function render(updateUrl = false) {
    const idx = [];
    for (let i = 0; i < N; i++) if (matches(i)) idx.push(i);
    const f = state.sort, dir = state.desc ? -1 : 1;
    idx.sort((a, b) => {
      const va = value(rows[a], f), vb = value(rows[b], f);
      return (va < vb ? -1 : va > vb ? 1 : 0) * dir || (rows[a][F.name] < rows[b][F.name] ? -1 : 1);
    });
    const hasFilter = state.q || state.areas.size > 0;
    countEl.innerHTML =
      `${int(idx.length)} of ${int(N)} modules${idx.length > 300 ? " · showing the first 300" : ""}` +
      (hasFilter ? ` · <button type="button" class="bk-clear-btn" id="mod-reset">Reset filters</button>` : "");
    const rst = document.getElementById("mod-reset");
    if (rst) {
      rst.onclick = () => {
        state.q = ""; q.value = "";
        state.areas.clear();
        chips.querySelectorAll("button[data-area]").forEach((b) => b.setAttribute("aria-pressed", "false"));
        render(true);
      };
    }
    const head = `<thead><tr>${cols.map(([c, l, r]) => `<th scope="col" class="sortable${r ? " r" : ""}" data-col="${c}" aria-sort="${state.sort === c ? (state.desc ? "descending" : "ascending") : "none"}">${l}${state.sort === c ? (state.desc ? " ↓" : " ↑") : ""}</th>`).join("")}</tr></thead>`;
    const body = idx.slice(0, 300).map((i) => {
      const r = rows[i];
      const doc = F.doc != null ? r[F.doc] : "";
      return `<tr data-i="${i}" aria-selected="${state.sel === i}">` +
        `<td class="modname"><div>${key(r[F.area])}${esc(r[F.name]).replace(/\./g, ".<wbr>")}</div>` +
        (doc ? `<div class="small muted" style="white-space:nowrap;overflow:hidden;text-overflow:ellipsis;max-width:36ch">${esc(doc)}</div>` : "") +
        `</td>` +
        `<td class="r">${human(r[F.code])}</td><td class="r">${int(r[F.theorems])}</td>` +
        `<td class="r">${int(r[F.reach])}</td><td class="r">${int(r[F.commits])}</td></tr>`;
    }).join("");
    listEl.innerHTML = `<table>${head}<tbody>${body}</tbody></table>`;
    listEl.querySelectorAll("th.sortable").forEach((th) => {
      th.onclick = () => {
        const c = th.dataset.col;
        if (state.sort === c) state.desc = !state.desc;
        else { state.sort = c; state.desc = c !== "name"; }
        if (sortOptions.some(([v]) => v === c)) sortSel.value = c;
        render(true);
      };
    });
    listEl.querySelectorAll("tbody tr").forEach((tr) => {
      tr.onclick = () => { state.showAllResting = false; select(+tr.dataset.i, true); };
    });
    if (updateUrl) pushHash();
  }

  // ---- Inline SVG Local Import Neighbourhood Mini-Graph -------------------------------------
  function shortLabel(name, max = 23) {
    const parts = name.split(".");
    let s = parts.length > 2 ? parts.slice(-2).join(".") : name;
    if (s.length > max) s = parts[parts.length - 1];
    return s.length > max ? s.slice(0, max - 1) + "…" : s;
  }

  function renderNeighbourhood(i, imps, imrs) {
    const topIn = imps.filter((d) => rows[d][F.name] !== "Init").slice(0, 6);
    const topOut = imrs.slice(0, 6);
    if (!topIn.length && !topOut.length) return "";

    const W = 560, NW = 158, NH = 34, GAP = 7, PAD_X = 8, PAD_Y = 22;
    const maxRows = Math.max(topIn.length, 1, topOut.length);
    const H = Math.max(106, PAD_Y + maxRows * (NH + GAP) + 10);
    const xL = PAD_X, xM = Math.round((W - NW) / 2), xR = W - PAD_X - NW;
    const colY = (cnt, k) => {
      const th = cnt * NH + Math.max(0, cnt - 1) * GAP;
      return PAD_Y + (H - PAD_Y - 6 - th) / 2 + k * (NH + GAP);
    };
    const midY = colY(1, 0);
    const curve = (x0, y0, x1, y1) => {
      const dx = (x1 - x0) * 0.46;
      return `M${x0.toFixed(1)},${y0.toFixed(1)} C${(x0 + dx).toFixed(1)},${y0.toFixed(1)} ${(x1 - dx).toFixed(1)},${y1.toFixed(1)} ${x1.toFixed(1)},${y1.toFixed(1)}`;
    };

    let edges = "";
    topIn.forEach((_, k) => {
      edges += `<path d="${curve(xL + NW, colY(topIn.length, k) + NH / 2, xM - 4, midY + NH / 2)}" fill="none" stroke="var(--axis)" stroke-width="1.3" marker-end="url(#m-arr)"/>`;
    });
    topOut.forEach((_, k) => {
      edges += `<path d="${curve(xM + NW, midY + NH / 2, xR - 4, colY(topOut.length, k) + NH / 2)}" fill="none" stroke="var(--s1)" stroke-opacity="0.65" stroke-width="1.3" marker-end="url(#m-arr-out)"/>`;
    });

    const nodeSvg = (idx, x, y, center) => {
      const rr = rows[idx];
      const tip = `${rr[F.name]}\n${rr[F.subarea]} · ${int(rr[F.code])} LOC · ${int(rr[F.theorems])} thms\nRebuilds: ${int(rr[F.reach])}${center ? "" : " · Click to hop"}`;
      return `<g class="dag-node"${center ? "" : ` data-hop="${idx}"`} data-tip="${esc(tip).replace(/\n/g, "&#10;")}">` +
        `<rect class="dag-box" x="${x}" y="${y.toFixed(1)}" width="${NW}" height="${NH}" rx="5" fill="${center ? "var(--raised)" : "var(--surface)"}" stroke="${center ? "var(--focus)" : "var(--line)"}" stroke-width="${center ? 2 : 1}"/>` +
        `<rect x="${x}" y="${y.toFixed(1)}" width="4" height="${NH}" rx="2" fill="${V.areaColor(rr[F.area])}"/>` +
        `<text x="${x + 9}" y="${(y + 14).toFixed(1)}" font-size="10.8" font-weight="${center ? 700 : 600}" fill="var(--ink)">${esc(shortLabel(rr[F.name]))}</text>` +
        `<text x="${x + 9}" y="${(y + 27).toFixed(1)}" font-size="9.5" fill="var(--muted)">${esc(`${human(rr[F.code])} LOC · ${int(rr[F.theorems])} thm`)}</text>` +
        `</g>`;
    };

    let nodes = "";
    if (topIn.length) {
      const extra = imps.length > topIn.length ? ` (top ${topIn.length} of ${int(imps.length)})` : ` (${int(topIn.length)})`;
      nodes += `<text x="${xL}" y="14" font-size="10.2" font-weight="600" fill="var(--ink2)">Direct imports${esc(extra)}</text>`;
      topIn.forEach((d, k) => { nodes += nodeSvg(d, xL, colY(topIn.length, k), false); });
    } else {
      nodes += `<text x="${xL + 10}" y="${(midY + NH / 2 + 4).toFixed(1)}" font-size="10.2" fill="var(--muted)">Foundation leaf</text>`;
    }
    nodes += `<text x="${xM + NW / 2}" y="14" text-anchor="middle" font-size="10.2" font-weight="600" fill="var(--ink)">This module</text>`;
    nodes += nodeSvg(i, xM, midY, true);
    if (topOut.length) {
      const extra = imrs.length > topOut.length ? ` (top ${topOut.length} of ${int(imrs.length)})` : ` (${int(topOut.length)})`;
      nodes += `<text x="${xR + NW}" y="14" text-anchor="end" font-size="10.2" font-weight="600" fill="var(--ink2)">Direct importers${esc(extra)}</text>`;
      topOut.forEach((d, k) => { nodes += nodeSvg(d, xR, colY(topOut.length, k), false); });
    } else {
      nodes += `<text x="${xR + NW - 10}" y="${(midY + NH / 2 + 4).toFixed(1)}" text-anchor="end" font-size="10.2" fill="var(--muted)">Endpoint module</text>`;
    }

    return `<div class="section-title">Local import neighbourhood <span class="muted" style="text-transform:none;font-weight:400">· click a module to hop</span></div>` +
      `<div class="dag-wrap"><svg data-dag="1" viewBox="0 0 ${W} ${H}" role="img" aria-label="Local import neighbourhood of ${esc(rows[i][F.name])}">` +
      `<defs>` +
      `<marker id="m-arr" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,1 L7,4 L0,7 Z" fill="var(--axis)"/></marker>` +
      `<marker id="m-arr-out" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,1 L7,4 L0,7 Z" fill="var(--s1)"/></marker>` +
      `</defs>${edges}${nodes}</svg></div>`;
  }

  // ---- detail ------------------------------------------------------------------------------
  const detail = document.getElementById("detail");
  const pct = (f, v) => Math.round(100 * V.percentile(sorted[f], v));
  function names(list, limit = 60) {
    if (!list.length) return `<p class="empty">None.</p>`;
    const items = list.slice(0, limit).map((i) =>
      `<a href="#m=${encodeURIComponent(rows[i][F.name])}" data-i="${i}">${esc(rows[i][F.name])}</a>`).join("");
    return `<div class="namelist">${items}${list.length > limit ? `<span class="muted">and ${int(list.length - limit)} more</span>` : ""}</div>`;
  }

  function select(i, updateUrl = true) {
    state.sel = i;
    const r = rows[i], m = r[F.name];
    const fullMod = meta.libRoot + "." + m;
    const srcRel = V.modPath(m) + ".lean";
    const imps = M.imports[i].slice().sort((a, b) => rows[b][F.reach] - rows[a][F.reach]);
    const imrs = importers[i].slice().sort((a, b) => rows[b][F.reach] - rows[a][F.reach]);
    const stat = (v, l, p) => `<div class="stat"><div class="v num">${v}</div><div class="l">${l}</div>${p ? `<div class="p">${p}</div>` : ""}</div>`;
    const declared = r[F.results_declared] || [];
    const restingIds = F.resting_ids != null ? (r[F.resting_ids] || []) : [];
    const restingCount = r[F.results_resting] || restingIds.length;
    const doc = F.doc != null ? r[F.doc] : "";
    const headlines = F.headlines != null ? (r[F.headlines] || []) : [];
    const unusedImps = F.unused_imports != null ? (r[F.unused_imports] || []) : [];
    const modGuides = F.guides != null ? (r[F.guides] || []) : [];
    const modTests = F.tests != null ? (r[F.tests] || []) : [];
    const rawModel = F.model != null ? r[F.model] : "";
    const model = typeof rawModel === "number" ? (MODELS[rawModel] || "") : rawModel;

    const actionLinks = [
      `<a href="${esc(V.apiModule(m))}">API documentation</a>`,
      `<a href="${esc(V.source(srcRel))}">Source</a>`,
      `<a href="atlas.html#m=${encodeURIComponent(m)}">Open on Atlas</a>`,
      r[F.last_pr] ? `<a href="${esc(V.pr(r[F.last_pr]))}">Last change: #${r[F.last_pr]}</a>` : "",
    ];
    modGuides.forEach((gi) => {
      const g = GUIDES[gi];
      if (g) actionLinks.push(`<a href="${esc(V.siteUrl(g.url))}">Guide: ${esc(g.title)}</a>`);
    });
    modTests.slice(0, 3).forEach((tp) => {
      const fullT = tp.startsWith("CslibFrontierTests/") ? tp : `CslibFrontierTests/${tp}`;
      actionLinks.push(`<a href="${esc(V.source(fullT))}">Test: <code>${esc(fullT.replace(/^CslibFrontierTests\//, ""))}</code></a>`);
    });

    const headlinesHtml = headlines.length
      ? `<div class="section-title">Public headline declarations</div><div class="decl-list">` +
        headlines.map(([rawN, kc, ln]) => {
          const fn = expandDecl(rawN);
          const kl = KIND_LABEL[kc] || "decl";
          const lnLink = ln ? `<a class="src-ln" href="${esc(V.source(srcRel, ln))}">#L${int(ln)}</a>` : "";
          return `<div class="decl-row"><span class="decl-kind dk-${esc(kc)}">${esc(kl)}</span>` +
            `<a class="grow" href="${esc(V.apiDecl(fullMod, fn))}"><code>${esc(fn)}</code></a>${lnLink}</div>`;
        }).join("") + `</div>`
      : "";

    let restingHtml = "";
    if (restingIds.length) {
      const cap = state.showAllResting ? restingIds.length : 20;
      const shownR = restingIds.slice(0, cap);
      const totalRest = Math.max(restingCount, restingIds.length);
      const isCapped = totalRest > restingIds.length;
      const baseTitle = RESTING_MODE === "cone"
        ? "Results resting on this module"
        : "Results importing this module";
      const countSuffix = shownR.length < totalRest
        ? `(first ${int(shownR.length)} of ${int(totalRest)})`
        : `(${int(totalRest)})`;
      let tailCtrl = "";
      if (restingIds.length > cap) {
        const btnText = isCapped
          ? `Show first ${int(restingIds.length)} of ${int(totalRest)}`
          : `Show all ${int(restingIds.length)}`;
        tailCtrl = ` <button type="button" class="bk-clear-btn" id="show-all-resting">${btnText}</button>`;
      } else if (isCapped) {
        tailCtrl = ` <span class="small muted">and ${int(totalRest - shownR.length)} more (<a href="results.html">browse all results</a>)</span>`;
      }
      restingHtml = `<div class="section-title">${baseTitle} ${countSuffix}</div>` +
        `<div class="namelist">${shownR.map((ri) => {
          const pair = resultsArr[ri];
          if (!pair) return "";
          return `<a href="results.html#r=${encodeURIComponent(pair[0])}">${esc(pair[1] || pair[0])}</a>`;
        }).join("")}${tailCtrl}</div>`;
    }

    let unusedImpsHtml = "";
    if (M.lean && unusedImps.length) {
      unusedImpsHtml = `<div class="section-title">Candidate unused imports (${int(unusedImps.length)})</div>` +
        `<div class="namelist">` + unusedImps.map((u) => {
          if (u.startsWith("=")) return `<code>${esc(u.slice(1))}</code>`;
          const di = byName.get(u);
          return di != null
            ? `<a href="#m=${encodeURIComponent(u)}" data-i="${di}"><code>${esc(u)}</code></a>`
            : `<code>${esc(u)}</code>`;
        }).join("") + `</div>` +
        `<p class="small muted" style="margin:4px 0 0">Candidates only: notation, tactic, and attribute imports leave no constant references.</p>`;
    }

    detail.innerHTML =
      `<div style="display:flex;flex-wrap:wrap;gap:6px;align-items:center">` +
      `<span class="tag">${key(r[F.area])}${esc(r[F.subarea])}</span>` +
      (model ? `<span class="tbadge tb-model tbadge-sm">${esc(model)}</span>` : "") +
      `</div>` +
      `<h2 style="margin:4px 0 2px" class="name">${esc(m)}</h2>` +
      (doc ? `<p class="mod-doc">${esc(doc)}</p>` : "") +
      `<div class="links">${actionLinks.filter(Boolean).join("")}</div>` +
      `<div class="stats">` +
      stat(human(r[F.code]), "lines of code", `${int(r[F.lines])} lines in all · larger than ${pct("code", r[F.code])}%`) +
      stat(int(r[F.theorems]), "theorems", `more than ${pct("theorems", r[F.theorems])}% of modules`) +
      stat(int(r[F.definitions]), "definitions", r[F.types] ? `${int(r[F.types])} types · ${int(r[F.instances])} instances` : "") +
      stat(int(r[F.reach]), "modules rebuild when it changes", `${(100 * r[F.reach] / Math.max(1, N)).toFixed(1)}% of the library`) +
      stat(int(r[F.depth]), "modules on its longest import chain", `deeper than ${pct("depth", r[F.depth])}%`) +
      stat(int(r[F.commits]), "commits have changed it", r[F.first] ? `first ${when(r[F.first])}` : "") +
      (RESTING_MODE !== "none" ? stat(int(restingCount), RESTING_MODE === "cone" ? "results rest on it" : "results import it", RESTING_MODE === "cone" ? "exact Lean census" : "via import graph") : "") +
      `</div>` +
      (r[F.last] ? `<p class="small">Last changed ${when(r[F.last])}.</p>` : "") +
      headlinesHtml +
      renderNeighbourhood(i, imps, imrs) +
      (declared.length ? `<div class="section-title">Results stated in this module (${int(declared.length)})</div><div class="namelist">${declared.map((id) => `<a href="results.html#r=${encodeURIComponent(id)}">${esc(resultsTitle.get(id) || id)}</a>`).join("")}</div>` : "") +
      restingHtml +
      unusedImpsHtml +
      (M.lean ? `<div class="section-title">Definitions nothing in the library uses (${int(r[F.unused].length)})</div>` +
        (r[F.unused].length ? `<div class="namelist">${r[F.unused].map((n) => `<a href="${esc(V.apiDecl(fullMod, n))}"><code>${esc(n)}</code></a>`).join("")}</div>` : `<p class="empty">None.</p>`) : "") +
      `<div class="section-title">Imports (${int(imps.length)})</div>${names(imps)}` +
      `<div class="section-title">Imported by (${int(imrs.length)})</div>${names(imrs)}`;

    detail.querySelectorAll("a[data-i]").forEach((a) => {
      a.onclick = (ev) => {
        ev.preventDefault();
        state.showAllResting = false;
        select(+a.dataset.i, true);
        detail.scrollTop = 0;
      };
    });
    detail.querySelectorAll(".dag-node[data-hop]").forEach((g) => {
      g.onclick = () => {
        V.hideTip();
        state.showAllResting = false;
        select(+g.dataset.hop, true);
        detail.scrollTop = 0;
      };
    });
    const sar = document.getElementById("show-all-resting");
    if (sar) {
      sar.onclick = () => { state.showAllResting = true; select(i, false); };
    }

    listEl.querySelectorAll("tbody tr").forEach((tr) => tr.setAttribute("aria-selected", String(+tr.dataset.i === i)));
    if (updateUrl) pushHash();
    if (window.innerWidth <= 900) detail.scrollIntoView({ behavior: "smooth", block: "start" });
  }

  // ---- initial state & hashchange ------------------------------------------------------------
  function applyHash(initial = false) {
    const h = V.getHash();
    state.q = (h.q || "").trim().toLowerCase();
    q.value = h.q || "";
    state.areas.clear();
    if (h.area) {
      h.area.split(",").filter(Boolean).forEach((a) => {
        if (areaModCount.has(a)) state.areas.add(a);
      });
    }
    chips.querySelectorAll("button[data-area]").forEach((b) => {
      b.setAttribute("aria-pressed", String(state.areas.has(b.dataset.area)));
    });
    const validSort = h.sort && (sortOptions.some(([v]) => v === h.sort) || cols.some(([c]) => c === h.sort));
    state.sort = validSort ? h.sort : "reach";
    if (sortOptions.some(([v]) => v === state.sort)) sortSel.value = state.sort;
    state.desc = h.dir === "asc" ? false : h.dir === "desc" ? true : state.sort !== "name";
    render(false);
    const target = h.m && byName.has(h.m) ? byName.get(h.m) : null;
    if (target != null && (initial || target !== state.sel)) {
      state.showAllResting = false;
      select(target, false);
    } else if (initial) {
      const firstTr = listEl.querySelector("tbody tr[data-i]");
      if (firstTr) select(+firstTr.dataset.i, false);
      else detail.innerHTML = `<p class="empty">Choose a module from the list, or search for one.</p>`;
    }
  }
  window.__csfCiteContext = () => {
    if (state.sel == null || !rows[state.sel]) return null;
    const m = rows[state.sel][F.name];
    const fullMod = meta.libRoot ? `${meta.libRoot}.${m}` : m;
    const src = V.source(V.modPath(m) + ".lean");
    return {
      label: "This module",
      title: fullMod,
      keySuffix: fullMod,
      hash: "m=" + encodeURIComponent(m),
      sourceUrl: src && /^https?:\/\//i.test(src) ? src : "",
    };
  };

  applyHash(true);
  window.addEventListener("hashchange", () => applyHash(false));
})();
