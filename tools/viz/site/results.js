// Statement-first result explorer: Lean signatures & docstrings, formatted BibTeX citations,
// honest verification/model/assumption trust badges, and interactive result dependency DAG.
"use strict";
(() => {
  const { data, meta, int, esc, key, highlightLean } = V;
  V.header("Results");

  const RP = data.results || {};
  const R = RP.results || [];
  const BIB = RP.bib || {};
  const ASSUMPTIONS = RP.assumptions || [];
  const GUIDES = RP.guides || [];
  const DEP_MODE = RP.dep_mode || "none";
  const byId = new Map(R.map((r, i) => [r.id, i]));
  const books = Object.fromEntries((data.books || []).map((b) => [b.key, b]));

  const MODEL_DESC = Object.fromEntries((RP.models || []).map(([m, d]) => [m, d]));
  const REVIEW_LIST = RP.review_levels || [
    ["human", "Human source-checked", "Verified against the primary source by a human reviewer."],
    ["external_agent", "Outside-fleet agent check", "Checked against the primary source by an outside-fleet agent (0 human reviews)."],
    ["agent", "Agent source-checked", "Checked against the primary source by a non-authoring agent (0 human reviews)."],
    ["recorded_located", "Recorded (locator verified)", "Recorded citation with explicit source theorem and section/page locator (not human-reviewed)."],
    ["recorded_unverified", "Recorded (locator unverified)", "One or more source theorem numbers or locators marked unverified."],
    ["original", "Independent formulation", "No external theorem correspondence or historical novelty claimed."],
  ];
  const REVIEW_META = Object.fromEntries(REVIEW_LIST.map(([k, l, d]) => [k, { label: l, desc: d }]));
  const REVIEW_STYLE = {
    human: ["tb-good", "✓"],
    external_agent: ["tb-agent", "◈"],
    agent: ["tb-agent", "◇"],
    recorded_located: ["tb-info", "§"],
    recorded_unverified: ["tb-warn", "◌"],
    original: ["tb-good", "★"],
  };
  const KERNEL_META = {
    verified: ["tb-good", "✓", "0 sorry", "Kernel-checked in Lean; zero sorryAx anywhere in its transitive dependency cone."],
    sorry: ["tb-crit", "⚠", "Contains sorryAx", "At least one declaration in its transitive cone references sorryAx."],
    missing: ["tb-warn", "⚠", "Partial cone", "One or more registered theorems were not found in the build output."],
    uncensused: ["tb-muted", "◌", "No .olean census", "Built from source text without --lean-lib; run the Lean census to inspect its kernel dependency cone."],
  };
  const ASS_STYLE = {
    standard: ["tb-info", "std"],
    novel: ["tb-warn", "novel"],
    vocabulary: ["tb-muted", "vocab"],
  };

  // Precompute rich search haystack per result (includes theorem names, authors, paper titles,
  // bib keys, assumptions, topic, area, model, and scope).
  const haystacks = R.map((r) => {
    const citeText = (r.sources || []).map(([bk, thm, loc]) => {
      const b = BIB[bk];
      return `${bk} ${thm} ${loc} ${b ? `${b.authors || ""} ${b.title || ""} ${b.year || ""}` : ""}`;
    }).join(" ");
    const assText = (r.assumptions || []).map((ai) => {
      const a = ASSUMPTIONS[ai];
      return a ? `${a.name} ${a.full} ${a.status}` : "";
    }).join(" ");
    const docText = (r.theorem_details || []).map((d) => d.doc || "").join(" ");
    return `${r.title} ${r.id} ${r.topic} ${r.canonical_topic || ""} ${r.area || ""} ${r.module || ""} ${r.model || ""} ${(r.theorems || []).map((t) => t[0]).join(" ")} ${citeText} ${assText} ${r.scope || ""} ${docText}`.toLowerCase();
  });

  const topicOf = (r) => r.canonical_topic || r.topic || "";
  const topicCounts = new Map();
  const areaCounts = new Map();
  R.forEach((r) => {
    const t = topicOf(r);
    if (t) topicCounts.set(t, (topicCounts.get(t) || 0) + 1);
    const a = r.area || "Other";
    areaCounts.set(a, (areaCounts.get(a) || 0) + 1);
  });
  const topics = [...topicCounts.keys()].sort((a, b) => a.localeCompare(b));
  const presentAreas = meta.areas.filter((a) => areaCounts.get(a) > 0);

  const defaultSort = RP.lean ? "cone" : (DEP_MODE !== "none" ? "used_by" : "title");
  const state = { q: "", area: "", topic: "", sort: defaultSort, badge: "", sel: null, expandDag: false };

  const q = document.getElementById("q");
  const areaSel = document.getElementById("area");
  const topicSel = document.getElementById("topic");
  const sortSel = document.getElementById("sort");
  const badgesEl = document.getElementById("badges");
  const listEl = document.getElementById("list");
  const countEl = document.getElementById("count");
  const detail = document.getElementById("detail");

  if (areaSel) {
    areaSel.innerHTML = `<option value="">All areas (${presentAreas.length})</option>` +
      presentAreas.map((a) => `<option value="${esc(a)}">${esc(a)} (${int(areaCounts.get(a))})</option>`).join("");
  }
  topicSel.innerHTML = `<option value="">All topics (${topics.length})</option>` +
    topics.map((t) => `<option value="${esc(t)}">${esc(t)} (${int(topicCounts.get(t))})</option>`).join("");

  const sortOpts = [
    ["cone", "Largest dependency cone"],
    ["used_by", "Most built upon (DAG)"],
    ["deps", "Deepest prerequisite results"],
    ["audit", "Cited by a textbook audit"],
    ["title", "Title (A–Z)"],
    ["topic", "Topic"],
  ];
  sortSel.innerHTML = sortOpts.map(([v, l]) => `<option value="${v}">${esc(l)}</option>`).join("");
  sortSel.value = state.sort;

  // ---- Badge filter chips -------------------------------------------------------------------
  function matchesBadge(r, b) {
    if (!b) return true;
    if (b === "kernel:verified") return r.kernel === "verified";
    if (b === "kernel:sorry") return r.kernel === "sorry";
    if (b.startsWith("review:")) return r.review === b.slice(7);
    if (b === "assumption:any") return (r.assumptions || []).length > 0;
    if (b === "assumption:novel") return (r.assumptions || []).some((i) => ASSUMPTIONS[i] && ASSUMPTIONS[i].status === "novel");
    if (b === "dag:connected") return ((r.deps && r.deps.length) || (r.used_by && r.used_by.length)) > 0;
    if (b === "guide:any") return (r.guides || []).length > 0;
    if (b.startsWith("model:")) return r.model === b.slice(6);
    return true;
  }

  const candidateBadges = [
    ["kernel:verified", "✓ 0 sorry", "Kernel-checked with zero sorryAx in dependency cone"],
    ["kernel:sorry", "⚠ sorryAx", "Dependency cone contains sorryAx"],
    ["review:human", "✓ Human source-checked", REVIEW_META.human.desc],
    ["review:external_agent", "◈ Outside-fleet check", REVIEW_META.external_agent.desc],
    ["review:agent", "◇ Agent source-checked", REVIEW_META.agent.desc],
    ["review:recorded_located", "§ Locator verified", REVIEW_META.recorded_located.desc],
    ["review:recorded_unverified", "◌ Locator unverified", REVIEW_META.recorded_unverified.desc],
    ["review:original", "★ Independent formulation", REVIEW_META.original.desc],
    ["assumption:any", "⚿ Crypto assumption", "Matched hardness assumption in assumptions.md"],
    ["guide:any", "📖 In Guide", "Featured or imported in the checked user guide"],
    ["model:Executable Lean", "Executable Lean", MODEL_DESC["Executable Lean"] || ""],
    ["model:Word RAM", "Word RAM", MODEL_DESC["Word RAM"] || ""],
    ["model:FreeM Query", "FreeM Query", MODEL_DESC["FreeM Query"] || ""],
    ["model:ProbComp / Crypto", "ProbComp / Crypto", MODEL_DESC["ProbComp / Crypto"] || ""],
    ["model:Multi-tape TM", "Multi-tape TM", MODEL_DESC["Multi-tape TM"] || ""],
    ["model:Circuit", "Circuit", MODEL_DESC["Circuit"] || ""],
    ["model:Mathematical", "Mathematical", MODEL_DESC["Mathematical"] || ""],
  ];
  const knownBadges = new Set([...candidateBadges.map(([id]) => id), "assumption:novel", "dag:connected"]);

  function buildBadgeChips() {
    if (!badgesEl) return;
    const active = candidateBadges
      .map(([id, label, tip]) => [id, label, tip, R.filter((r) => matchesBadge(r, id)).length])
      .filter(([id, , , n]) => n > 0 || id === state.badge);
    badgesEl.innerHTML = active.map(([id, label, tip, n]) =>
      `<button type="button" class="chip" data-badge="${esc(id)}" aria-pressed="${state.badge === id}"${tip ? ` data-tip="${esc(tip)}"` : ""}>` +
      `${esc(label)} <span class="muted num" style="margin-left:4px">${int(n)}</span></button>`
    ).join("");
    badgesEl.querySelectorAll("button[data-badge]").forEach((btn) => {
      btn.onclick = () => {
        const id = btn.dataset.badge;
        state.badge = state.badge === id ? "" : id;
        syncBadgeButtons();
        render(true);
      };
    });
  }
  function syncBadgeButtons() {
    if (!badgesEl) return;
    badgesEl.querySelectorAll("button[data-badge]").forEach((btn) => {
      btn.setAttribute("aria-pressed", String(btn.dataset.badge === state.badge));
    });
  }
  buildBadgeChips();

  function pushHash() {
    V.setHash({
      r: state.sel != null && R[state.sel] ? R[state.sel].id : "",
      q: state.q,
      area: state.area,
      topic: state.topic,
      badge: state.badge,
      sort: state.sort === defaultSort ? "" : state.sort,
    });
  }

  q.oninput = () => { state.q = q.value.trim().toLowerCase(); render(true); };
  if (areaSel) areaSel.onchange = () => { state.area = areaSel.value; render(true); };
  topicSel.onchange = () => { state.topic = topicSel.value; render(true); };
  sortSel.onchange = () => { state.sort = sortSel.value; render(true); };

  const coneSize = (r) => (r.cone ? r.cone.declarations : -1);
  const maxCone = Math.max(1, ...R.map(coneSize));

  function matches(i) {
    const r = R[i];
    if (state.area && r.area !== state.area) return false;
    if (state.topic && topicOf(r) !== state.topic && r.topic !== state.topic) return false;
    if (state.badge && !matchesBadge(r, state.badge)) return false;
    if (!state.q) return true;
    const hay = haystacks[i];
    return state.q.split(/\s+/).every((t) => hay.includes(t));
  }

  function reviewBadge(revKey, small = false) {
    const rm = REVIEW_META[revKey] || { label: revKey, desc: "" };
    const [cls, icon] = REVIEW_STYLE[revKey] || ["tb-muted", "·"];
    return `<span class="tbadge ${cls}${small ? " tbadge-sm" : ""}" data-tip="${esc(rm.desc)}">${icon} ${esc(rm.label)}</span>`;
  }
  function kernelBadge(kKey, small = false) {
    const [cls, icon, label, tip] = KERNEL_META[kKey] || KERNEL_META.uncensused;
    return `<span class="tbadge ${cls}${small ? " tbadge-sm" : ""}" data-tip="${esc(tip)}">${icon} ${esc(label)}</span>`;
  }
  function modelBadge(model, small = false) {
    if (!model) return "";
    const tip = MODEL_DESC[model] || "";
    return `<span class="tbadge tb-model${small ? " tbadge-sm" : ""}"${tip ? ` data-tip="${esc(tip)}"` : ""}>${esc(model)}</span>`;
  }

  function render(updateUrl = false) {
    const idx = [];
    for (let i = 0; i < R.length; i++) if (matches(i)) idx.push(i);
    const cmp = {
      cone: (a, b) => coneSize(R[b]) - coneSize(R[a]) || (R[b].used_by_total || 0) - (R[a].used_by_total || 0) || R[a].title.localeCompare(R[b].title),
      used_by: (a, b) => (R[b].used_by_total || 0) - (R[a].used_by_total || 0) || (R[b].used_by || []).length - (R[a].used_by || []).length || R[a].title.localeCompare(R[b].title),
      deps: (a, b) => (R[b].deps_total || 0) - (R[a].deps_total || 0) || coneSize(R[b]) - coneSize(R[a]) || R[a].title.localeCompare(R[b].title),
      title: (a, b) => R[a].title.localeCompare(R[b].title),
      topic: (a, b) => topicOf(R[a]).localeCompare(topicOf(R[b])) || R[a].title.localeCompare(R[b].title),
      audit: (a, b) => R[b].audit.length - R[a].audit.length || coneSize(R[b]) - coneSize(R[a]) || R[a].title.localeCompare(R[b].title),
    }[state.sort] || ((a, b) => R[a].title.localeCompare(R[b].title));
    idx.sort(cmp);

    const LIMIT = 400;
    const shown = idx.slice(0, LIMIT);
    const resetBtn = (state.q || state.area || state.topic || state.badge)
      ? ` · <button type="button" class="bk-clear-btn" id="reset-filters">Reset filters</button>`
      : "";
    countEl.innerHTML = `${int(idx.length)} of ${int(R.length)} results` +
      (idx.length > LIMIT ? ` · showing first ${int(LIMIT)}` : "") + resetBtn;
    const rb = document.getElementById("reset-filters");
    if (rb) {
      rb.onclick = () => {
        state.q = ""; q.value = "";
        state.area = ""; if (areaSel) areaSel.value = "";
        state.topic = ""; topicSel.value = "";
        state.badge = ""; syncBadgeButtons();
        render(true);
      };
    }

    const metricHeader = RP.lean ? "Cone" : "Built on";
    listEl.innerHTML =
      `<table><thead><tr><th scope="col">Result</th><th scope="col" class="r">${metricHeader}</th></tr></thead><tbody>` +
      shown.map((i) => {
        const r = R[i];
        const bar = r.cone
          ? `<div style="width:96px;margin-left:auto">${V.meter(meta.areas.map((a, k) => [a, r.cone.areas[k], V.areaColor(a)]), maxCone)}</div>`
          : "";
        const rightVal = r.cone
          ? `${int(r.cone.declarations)}${bar}`
          : (r.used_by_total ? `<span title="Used by ${int(r.used_by_total)} downstream results">+${int(r.used_by_total)}</span>` : `<span class="muted">·</span>`);
        const assTag = (r.assumptions && r.assumptions.length)
          ? `<span class="tbadge tb-info tbadge-sm">⚿ ${r.assumptions.length}</span>`
          : "";
        return `<tr data-i="${i}" aria-selected="${state.sel === i}">` +
          `<td><div>${esc(r.title)}</div>` +
          `<div class="res-row-badges"><span class="tag">${key(r.area || "Other")}${esc(topicOf(r))}</span>` +
          `${modelBadge(r.model, true)}${reviewBadge(r.review, true)}${assTag}</div></td>` +
          `<td class="r num">${rightVal}</td></tr>`;
      }).join("") + `</tbody></table>`;
    listEl.querySelectorAll("tbody tr").forEach((tr) => {
      tr.onclick = () => { state.expandDag = false; select(+tr.dataset.i, true); };
    });
    if (updateUrl) pushHash();
  }

  // ---- Interactive SVG Result Dependency DAG -----------------------------------------------
  function trunc(s, n) {
    return s.length > n ? s.slice(0, n - 1).trimEnd() + "…" : s;
  }

  function renderResultDag(r) {
    const preIds = (r.deps || []).filter((id) => byId.has(id));
    const postIds = (r.used_by || []).filter((id) => byId.has(id));
    if (!preIds.length && !postIds.length) {
      return "";
    }
    const CAP = state.expandDag ? 28 : 7;
    const pre = preIds.slice(0, CAP);
    const post = postIds.slice(0, CAP);
    const preMore = preIds.length - pre.length;
    const postMore = postIds.length - post.length;

    const NW = 166, NH = 38, GAP = 8, PAD_X = 10, PAD_Y = 24;
    const W = 580;
    const maxRows = Math.max(pre.length, 1, post.length);
    const H = Math.max(118, PAD_Y + maxRows * (NH + GAP) + 12);
    const xLeft = PAD_X;
    const xMid = Math.round((W - NW) / 2);
    const xRight = W - PAD_X - NW;
    const colY = (count, k) => {
      const totalH = count * NH + Math.max(0, count - 1) * GAP;
      const startY = PAD_Y + (H - PAD_Y - 8 - totalH) / 2;
      return startY + k * (NH + GAP);
    };
    const midY = colY(1, 0);

    let edges = "";
    const curve = (x0, y0, x1, y1) => {
      const dx = (x1 - x0) * 0.48;
      return `M${x0.toFixed(1)},${y0.toFixed(1)} C${(x0 + dx).toFixed(1)},${y0.toFixed(1)} ${(x1 - dx).toFixed(1)},${y1.toFixed(1)} ${x1.toFixed(1)},${y1.toFixed(1)}`;
    };
    pre.forEach((_, k) => {
      const y0 = colY(pre.length, k) + NH / 2;
      edges += `<path d="${curve(xLeft + NW, y0, xMid - 4, midY + NH / 2)}" fill="none" stroke="var(--axis)" stroke-width="1.4" marker-end="url(#dag-arrow)"/>`;
    });
    post.forEach((_, k) => {
      const y1 = colY(post.length, k) + NH / 2;
      edges += `<path d="${curve(xMid + NW, midY + NH / 2, xRight - 4, y1)}" fill="none" stroke="var(--s1)" stroke-opacity="0.65" stroke-width="1.4" marker-end="url(#dag-arrow-out)"/>`;
    });

    function drawNode(res, x, y, isCenter, badgeTxt) {
      const col = V.areaColor(res.area || "Other");
      const l1 = trunc(res.title, 24);
      const l2 = trunc(badgeTxt || topicOf(res) || res.module || res.id, 26);
      const stroke = isCenter ? "var(--focus)" : "var(--line)";
      const sw = isCenter ? "2" : "1";
      const fill = isCenter ? "var(--raised)" : "var(--surface)";
      const tip = `${res.title}\n${res.area || ""} · ${topicOf(res)}${res.module ? `\nModule: ${res.module}` : ""}${isCenter ? "" : "\nClick to open result"}`;
      return `<g class="dag-node"${isCenter ? "" : ` data-rid="${esc(res.id)}"`} data-tip="${esc(tip).replace(/\n/g, "&#10;")}">` +
        `<rect class="dag-box" x="${x}" y="${y.toFixed(1)}" width="${NW}" height="${NH}" rx="6" fill="${fill}" stroke="${stroke}" stroke-width="${sw}"/>` +
        `<rect x="${x}" y="${y.toFixed(1)}" width="4.5" height="${NH}" rx="2" fill="${col}"/>` +
        `<text x="${x + 10}" y="${(y + 15.5).toFixed(1)}" font-size="11" font-weight="${isCenter ? 700 : 600}" fill="var(--ink)">${esc(l1)}</text>` +
        `<text x="${x + 10}" y="${(y + 29.5).toFixed(1)}" font-size="9.8" fill="var(--muted)">${esc(l2)}</text>` +
        `</g>`;
    }

    let nodes = "";
    if (pre.length) {
      nodes += `<text x="${xLeft}" y="14" font-size="10.5" font-weight="600" fill="var(--ink2)">Prerequisites (${int(preIds.length)} direct${r.deps_total > preIds.length ? `, ${int(r.deps_total)} total` : ""})</text>`;
      pre.forEach((id, k) => {
        const pr = R[byId.get(id)];
        const up = pr.deps_total ? `← ${int(pr.deps_total)} earlier · ${topicOf(pr)}` : topicOf(pr);
        nodes += drawNode(pr, xLeft, colY(pre.length, k), false, up);
      });
    } else {
      nodes += `<text x="${xLeft + 12}" y="${(midY + NH / 2 + 4).toFixed(1)}" font-size="10.5" fill="var(--muted)">No registered prerequisites</text>`;
    }

    nodes += `<text x="${xMid + NW / 2}" y="14" text-anchor="middle" font-size="10.5" font-weight="600" fill="var(--ink)">Selected result</text>`;
    nodes += drawNode(r, xMid, midY, true, `${int((r.theorems || []).length)} theorem${(r.theorems || []).length === 1 ? "" : "s"}`);

    if (post.length) {
      nodes += `<text x="${xRight + NW}" y="14" text-anchor="end" font-size="10.5" font-weight="600" fill="var(--ink2)">Built upon by (${int(postIds.length)} direct${r.used_by_total > postIds.length ? `, ${int(r.used_by_total)} total` : ""})</text>`;
      post.forEach((id, k) => {
        const dr = R[byId.get(id)];
        const dn = dr.used_by_total ? `${topicOf(dr)} · +${int(dr.used_by_total)} further →` : topicOf(dr);
        nodes += drawNode(dr, xRight, colY(post.length, k), false, dn);
      });
    } else {
      nodes += `<text x="${xRight + NW - 12}" y="${(midY + NH / 2 + 4).toFixed(1)}" text-anchor="end" font-size="10.5" fill="var(--muted)">Leaf result</text>`;
    }

    const modeLabel = DEP_MODE === "theorem"
      ? "Exact theorem-level dependency cone (transitively reduced)"
      : DEP_MODE === "cone-module"
        ? "Module-level dependency cone (transitively reduced)"
        : "Module-import graph fallback (approximate; build with --lean-lib for exact theorem cones)";
    const moreCount = preMore + postMore;
    const capNote = state.expandDag && moreCount > 0
      ? ` <span class="muted">(+${int(moreCount)} more not shown)</span>`
      : "";
    const toggleBtn = (moreCount > 0 || state.expandDag)
      ? `<button type="button" class="bk-clear-btn" id="dag-expand">${state.expandDag ? "Show compact graph" : `Show +${int(moreCount)} more neighbours`}</button>`
      : "";

    return `<div class="section-title">Result dependency graph</div>` +
      `<div class="dag-meta"><span>${esc(modeLabel)}${capNote}</span>${toggleBtn}</div>` +
      `<div class="dag-wrap"><svg data-dag="1" viewBox="0 0 ${W} ${H}" role="img" aria-label="Result dependency graph for ${esc(r.title)}">` +
      `<defs>` +
      `<marker id="dag-arrow" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,1 L7,4 L0,7 Z" fill="var(--axis)"/></marker>` +
      `<marker id="dag-arrow-out" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,1 L7,4 L0,7 Z" fill="var(--s1)"/></marker>` +
      `</defs>${edges}${nodes}</svg></div>`;
  }

  // ---- Formatted Bibliography Citation Card -------------------------------------------------
  function renderCitation([bibKey, srcThm, locator]) {
    const b = BIB[bibKey];
    const pinParts = [];
    if (srcThm) pinParts.push(`<span class="cite-pin">${esc(srcThm)}</span>`);
    else pinParts.push(`<span class="muted">theorem number unverified</span>`);
    if (locator) pinParts.push(`<span>${esc(locator)}</span>`);
    else if (srcThm) pinParts.push(`<span class="muted">locator unverified</span>`);

    let workHtml = "";
    const links = [];
    if (b) {
      const auth = b.authors ? `${esc(b.authors)}` : "";
      const yr = b.year ? ` (${esc(b.year)})` : "";
      const title = b.title ? `“${esc(b.title)}”` : "";
      const venue = b.venue ? `<span class="cite-venue">${esc(b.venue)}</span>` : "";
      workHtml = `<div class="cite-work">${[auth + yr, title, venue].filter(Boolean).join(", ")}.</div>`;
      if (b.note) workHtml += `<div class="cite-note">${esc(b.note)}</div>`;
      if (b.doi) links.push(`<a href="https://doi.org/${esc(encodeURI(b.doi))}" target="_blank" rel="noopener">DOI ↗</a>`);
      if (b.arxiv) links.push(`<a href="https://arxiv.org/abs/${esc(b.arxiv.split("/").map(encodeURIComponent).join("/"))}" target="_blank" rel="noopener">arXiv:${esc(b.arxiv)} ↗</a>`);
      if (b.iacr) links.push(`<a href="https://eprint.iacr.org/${esc(encodeURI(b.iacr))}" target="_blank" rel="noopener">ePrint ${esc(b.iacr)} ↗</a>`);
      if (b.url && /^https?:\/\//i.test(b.url)) {
        links.push(`<a href="${esc(b.url)}" target="_blank" rel="noopener">Paper ↗</a>`);
      }
      if (bibKey) links.push(`<a href="${esc(V.apiRef(bibKey))}"><code>[${esc(bibKey)}]</code></a>`);
      if (b.line && meta.repoUrl) {
        const bibFile = b.file || "references.bib";
        const bibLabel = bibFile === "references.bib" ? `bib#L${int(b.line)}` : `${bibFile}#L${int(b.line)}`;
        links.push(`<a href="${esc(V.source(bibFile, b.line))}">${esc(bibLabel)}</a>`);
      }
    } else if (bibKey) {
      links.push(`<a href="${esc(V.apiRef(bibKey))}"><code>[${esc(bibKey)}]</code></a>`);
      if (meta.repoUrl) links.push(`<a href="${esc(V.source("references.bib"))}">references.bib</a>`);
    }

    return `<li class="cite-item">` +
      `<div>${pinParts.join(" · ")}</div>` +
      `${workHtml}` +
      (links.length ? `<div class="cite-links">${links.join("")}</div>` : "") +
      `</li>`;
  }

  // ---- Detail pane --------------------------------------------------------------------------
  function select(i, updateUrl = true) {
    state.sel = i;
    const r = R[i];
    const canon = topicOf(r);
    const topicLabel = r.topic && r.topic !== canon ? `${canon} (${r.topic})` : canon;
    let html = `<div class="tag">${key(r.area || "Other")}${esc(r.area || "Other")}${topicLabel ? ` · ${esc(topicLabel)}` : ""}</div>`;
    html += `<h2 style="margin:4px 0 6px">${esc(r.title)}</h2>`;

    // 1. Honest Trust & Assurance Badges
    const assBadges = (r.assumptions || []).map((ai) => {
      const a = ASSUMPTIONS[ai];
      if (!a) return "";
      const [cls, tag] = ASS_STYLE[a.status] || ["tb-muted", a.status];
      const warn = a.locator_verified === false ? " · locator unverified" : "";
      return `<span class="tbadge ${cls}" data-tip="${esc(`${a.full} (${a.status}${warn})\n${a.source || ""}`)}">⚿ ${esc(a.name)} <span class="muted">(${esc(tag)})</span></span>`;
    }).join("");
    html += `<div class="trust-row">${kernelBadge(r.kernel)}${modelBadge(r.model)}${reviewBadge(r.review)}${assBadges}</div>`;
    if (r.locators_verified === false) {
      html += '<p class="small">At least one cited theorem or source location is unverified.</p>';
    }
    if (r.review_note) {
      html += `<p class="small muted" style="margin:2px 0 8px">Review note: ${esc(r.review_note)}</p>`;
    }

    // 2. Exact links: registry file#Lline, module, atlas, API, guide chapters, test files
    const regHref = r.registry_file
      ? V.source(r.registry_file, r.registry_line || undefined)
      : V.source("CslibFrontierResults/Entries.lean");
    const regLoc = r.registry_file
      ? `${r.registry_file.replace(/^CslibFrontierResults\//, "")}${r.registry_line ? `#L${r.registry_line}` : ""}`
      : r.id;
    const navLinks = [
      `<a href="${esc(regHref)}" title="Registry entry ${esc(r.id)}">Registry: <code>${esc(regLoc)}</code></a>`,
      r.module ? `<a href="modules.html#m=${encodeURIComponent(r.module)}">Module: ${esc(r.module)}</a>` : "",
      r.module ? `<a href="atlas.html#m=${encodeURIComponent(r.module)}">Atlas</a>` : "",
      r.module ? `<a href="${esc(V.apiModule(r.module))}">API page</a>` : "",
    ];
    (r.guides || []).forEach((gi) => {
      const g = GUIDES[gi];
      if (g) navLinks.push(`<a href="${esc(V.siteUrl(g.url))}">Guide: ${esc(g.title)}</a>`);
    });
    (r.tests || []).slice(0, 3).forEach((tp) => {
      const shortT = tp.replace(/^CslibFrontierTests\//, "");
      navLinks.push(`<a href="${esc(V.source(tp))}">Test: <code>${esc(shortT)}</code></a>`);
    });
    html += `<div class="links">${navLinks.filter(Boolean).join("")}</div>`;

    // 3. Statement-first Lean headline theorem signatures & docstrings
    const thms = r.theorems || [];
    const rawDetails = r.theorem_details || [];
    const details = thms.length
      ? thms.map(([n, m], ti) => {
          const extra = rawDetails[ti] || {};
          return {
            name: extra.name || n,
            module: extra.module || m,
            line: extra.line,
            sig: extra.sig,
            doc: extra.doc,
          };
        })
      : rawDetails;
    html += `<div class="section-title">Formalized statement${details.length === 1 ? "" : "s"} (${int(details.length)})</div>`;
    html += `<div class="stmt-list">` + details.map((d) => {
      const mod = d.module || (r.module ? `CslibFrontier.${r.module}` : "");
      const modRel = mod ? mod.replace(/\./g, "/") + ".lean" : "";
      const apiLink = mod ? `<a href="${esc(V.apiDecl(mod, d.name))}">API docs</a>` : "";
      const srcLink = modRel
        ? `<a href="${esc(V.source(modRel, d.line || undefined))}">Source${d.line ? ` #L${int(d.line)}` : ""}</a>`
        : "";
      const nameHtml = mod
        ? `<a class="stmt-name" href="${esc(V.apiDecl(mod, d.name))}"><code>${esc(d.name)}</code></a>`
        : `<code class="stmt-name">${esc(d.name)}</code>`;
      return `<div class="stmt-card">` +
        `<div class="stmt-head">${nameHtml}<span class="stmt-actions">${apiLink}${srcLink}</span></div>` +
        (d.doc ? `<div class="stmt-doc">${esc(d.doc)}</div>` : "") +
        (d.sig ? `<pre class="stmt-code">${highlightLean(d.sig)}</pre>` : "") +
        `</div>`;
    }).join("") + `</div>`;

    if (r.corollaries && r.corollaries.length) {
      html += `<div class="section-title">Corollaries (${int(r.corollaries.length)})</div><div class="namelist">` +
        r.corollaries.map(([cn, cm, cln]) => {
          const api = cm ? `<a href="${esc(V.apiDecl(cm, cn))}"><code>${esc(cn)}</code></a>` : `<code>${esc(cn)}</code>`;
          const src = (cm && cln) ? ` <a class="small muted" href="${esc(V.source(cm.replace(/\./g, "/") + ".lean", cln))}">#L${int(cln)}</a>` : "";
          return `<span>${api}${src}</span>`;
        }).join("") + `</div>`;
    }

    // 4. Scope & model notes
    if (r.scope) {
      html += `<div class="section-title">Scope &amp; formal setting</div>` +
        `<p class="small" style="max-width:78ch;margin:0">${esc(r.scope)}</p>`;
    }

    // 5. Formatted Bibliography Citations
    if (r.sources && r.sources.length) {
      html += `<div class="section-title">${r.original ? "Background reference" : "Cited source"}${r.sources.length === 1 ? "" : "s"}</div>` +
        `<ul class="cite-list">${r.sources.map(renderCitation).join("")}</ul>`;
    } else if (r.original) {
      html += `<div class="section-title">Provenance</div><p class="small">Independent formulation. No external theorem correspondence or historical novelty claimed.</p>`;
    }

    // 6. Matched Cryptographic Assumptions (with status & non-vacuity witness links)
    if (r.assumptions && r.assumptions.length) {
      html += `<div class="section-title">Cryptographic assumptions (${int(r.assumptions.length)})</div><ul class="cite-list">` +
        r.assumptions.map((ai) => {
          const a = ASSUMPTIONS[ai];
          if (!a) return "";
          const [cls] = ASS_STYLE[a.status] || ["tb-muted"];
          const invHref = V.source(a.file || "manual/programs-crypto-and-probability/assumptions.md", a.line || undefined);
          const locFlag = a.locator_verified === false
            ? ` <span class="tbadge tb-warn tbadge-sm">locator not verified</span>`
            : "";
          const links = [`<a href="${esc(invHref)}">Assumptions inventory${a.line ? ` #L${int(a.line)}` : ""}</a>`];
          if (a.nonvacuity_file) {
            const nvLabel = a.nonvacuity_decl
              ? `Non-vacuity: ${a.nonvacuity_decl}`
              : `Non-vacuity: ${a.nonvacuity_file.split("/").pop()}`;
            links.push(`<a href="${esc(V.source(a.nonvacuity_file))}">${esc(nvLabel)}</a>`);
          }
          (a.bib_keys || []).slice(0, 2).forEach((bk) => {
            links.push(`<a href="${esc(V.apiRef(bk))}"><code>[${esc(bk)}]</code></a>`);
          });
          return `<li class="cite-item">` +
            `<div><code><b>${esc(a.name)}</b></code> <span class="tbadge ${cls} tbadge-sm">${esc(a.status)}</span>${locFlag}</div>` +
            (a.source ? `<div class="small" style="margin-top:3px">${esc(a.source)}</div>` : "") +
            `<div class="cite-links">${links.join("")}</div></li>`;
        }).join("") + `</ul>`;
    }

    // 7. Interactive Result-to-Result Dependency DAG
    html += renderResultDag(r);

    // 8. Textbook Audit Rows Citing This Result
    if (r.audit && r.audit.length) {
      html += `<div class="section-title">Textbook audit rows citing it (${int(r.audit.length)})</div>` +
        `<ul style="margin:0;padding-left:18px">` +
        r.audit.map(([book, id, cls, line, path]) => {
          const b = books[book];
          const label = b ? (b.short_title || b.title) : book;
          const tbHref = `textbooks.html#book=${encodeURIComponent(book)}&q=${encodeURIComponent(id)}`;
          const mdHref = V.source(path || (b ? b.path : ""), line);
          return `<li class="small"><a href="${tbHref}"><b>${esc(label)} ${esc(id)}</b></a> · ${esc(cls)} · <a class="muted" href="${esc(mdHref)}">audit#L${int(line)}</a></li>`;
        }).join("") + `</ul>`;
    }

    // 9. Library Dependency Cone (Lean census)
    if (r.cone) {
      const c = r.cone;
      html += `<div class="section-title">Library dependency cone</div>` +
        `<div class="stats"><div class="stat"><div class="v num">${int(c.declarations)}</div><div class="l">library declarations, directly or transitively</div></div>` +
        `<div class="stat"><div class="v num">${int(c.modules)}</div><div class="l">modules</div></div>` +
        `<div class="stat"><div class="v">${c.sorry ? "⚠ sorry" : "✓ none"}</div><div class="l">${c.sorry ? "its cone contains sorryAx" : "sorryAx anywhere in its cone"}</div></div></div>` +
        V.meter(meta.areas.map((a, k) => [a, c.areas[k], V.areaColor(a)])) +
        `<div class="legend" style="margin-top:6px">${meta.areas.map((a, k) => c.areas[k] ? `<span class="tag">${key(a)}${esc(a)} <span class="num">${int(c.areas[k])}</span></span>` : "").join("")}</div>` +
        (c.found < c.requested ? `<p class="small">⚠ ${int(c.requested - c.found)} of its ${int(c.requested)} theorems are not in the build.</p>` : "") +
        `<div class="section-title">Modules carrying the most of it</div><table><tbody>` +
        c.top.map(([m, n]) => `<tr><td class="name"><a href="modules.html#m=${encodeURIComponent(m)}">${esc(m)}</a></td><td class="r num">${int(n)}</td></tr>`).join("") +
        `</tbody></table>`;
    } else {
      html += `<p class="empty" style="margin-top:14px">Declaration-level dependency cone requires the nightly Lean census (<code>--lean-lib</code>).</p>`;
    }

    detail.innerHTML = html;

    // Bind interactive DAG clicks & expand toggle.
    detail.querySelectorAll(".dag-node[data-rid]").forEach((g) => {
      g.onclick = () => {
        const idx = byId.get(g.dataset.rid);
        if (idx != null) {
          V.hideTip();
          state.expandDag = false;
          select(idx, true);
          detail.scrollTop = 0;
        }
      };
    });
    const expBtn = document.getElementById("dag-expand");
    if (expBtn) {
      expBtn.onclick = () => {
        state.expandDag = !state.expandDag;
        select(i, false);
      };
    }

    listEl.querySelectorAll("tbody tr").forEach((tr) => tr.setAttribute("aria-selected", String(+tr.dataset.i === i)));
    if (updateUrl) pushHash();
    if (window.innerWidth <= 900) detail.scrollIntoView({ behavior: "smooth", block: "start" });
  }

  // ---- Initial URL hash state + hashchange listener -----------------------------------------
  function applyHash(initial = false) {
    const h = V.getHash();
    state.q = (h.q || "").trim().toLowerCase();
    q.value = h.q || "";
    state.area = h.area && areaCounts.has(h.area) ? h.area : "";
    if (areaSel) areaSel.value = state.area;
    state.topic = h.topic && topics.includes(h.topic) ? h.topic : "";
    topicSel.value = state.topic;
    state.badge = h.badge && knownBadges.has(h.badge) ? h.badge : "";
    syncBadgeButtons();
    state.sort = h.sort && sortOpts.some(([v]) => v === h.sort) ? h.sort : defaultSort;
    sortSel.value = state.sort;
    render(false);
    if (h.r && byId.has(h.r)) {
      const idx = byId.get(h.r);
      if (initial || idx !== state.sel) {
        state.expandDag = false;
        select(idx, false);
      }
    } else if (initial) {
      if (!RP.registry) {
        detail.innerHTML = `<p class="empty">The results registry was not available to this build.</p>`;
      } else if (R.length) {
        // Open the first visible result so statements are immediately front and center!
        const firstRow = listEl.querySelector("tbody tr[data-i]");
        if (firstRow) select(+firstRow.dataset.i, false);
      }
    }
  }

  window.__csfCiteContext = () => {
    if (state.sel == null || !R[state.sel]) return null;
    const r = R[state.sel];
    const src = r.module
      ? V.source(V.modPath(r.module) + ".lean")
      : (r.registry_file ? V.source(r.registry_file, r.registry_line || undefined) : "");
    return {
      label: "This formalization",
      title: r.title,
      keySuffix: r.id || r.title,
      hash: "r=" + encodeURIComponent(r.id),
      sourceUrl: src && /^https?:\/\//i.test(src) ? src : "",
      disclaimer: "Cites the Lean formalization in cslib-frontier (see Cited sources below for primary papers).",
    };
  };

  applyHash(true);
  window.addEventListener("hashchange", () => applyHash(false));
})();
