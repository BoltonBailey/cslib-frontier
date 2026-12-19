// Interactive Crypto Assumption -> Primitive -> Protocol -> Standard Reduction Graph.
// Zero dependencies; consumes embedded JSON payload from `<script id="data">`.
"use strict";

(() => {
  const { data, int, esc } = V;
  V.header("Crypto Graph");

  const G = data.graph || {};
  const S = G.summary || {};
  const NODES = G.nodes || [];
  const EDGES = G.edges || [];
  const STANDARDS = G.standards || [];
  const WITNESSES = G.reductionWitnesses || {};

  const nodeById = new Map(NODES.map((n) => [n.id, n]));
  const fwdAcyclic = new Map();
  const revAcyclic = new Map();
  const fwdAll = new Map();
  const revAll = new Map();

  NODES.forEach((n) => {
    fwdAcyclic.set(n.id, []);
    revAcyclic.set(n.id, []);
    fwdAll.set(n.id, []);
    revAll.set(n.id, []);
  });
  EDGES.forEach((e) => {
    if (!nodeById.has(e.source) || !nodeById.has(e.target)) return;
    fwdAll.get(e.source).push(e);
    revAll.get(e.target).push(e);
    if (e.acyclic !== false) {
      fwdAcyclic.get(e.source).push(e);
      revAcyclic.get(e.target).push(e);
    }
  });

  const TIER_ORDER = { assumption: 0, primitive: 1, protocol: 2, standard: 3 };
  const TIER_LABEL = {
    assumption: "Hardness Assumption",
    primitive: "Primitive",
    protocol: "Protocol",
    standard: "Standard / Spec",
  };
  const TIER_SHORT = {
    assumption: "Assumptions",
    primitive: "Primitives",
    protocol: "Protocols",
    standard: "Standards",
  };

  function tierColor(n) {
    if (n.tier === "assumption") {
      if (n.assumptionStatus === "novel") return "var(--s2)";
      if (n.assumptionStatus === "vocabulary") return "var(--muted)";
      return "var(--s7)";
    }
    if (n.tier === "primitive") return "var(--s1)";
    if (n.tier === "protocol") return "var(--s3)";
    if (n.tier === "standard") return "var(--s4)";
    return "var(--other)";
  }

  function pptBadgeHtml(status) {
    if (status === "certified") return '<span class="cg-badge cg-badge-good">✓ PPT certified</span>';
    if (status === "gap") return '<span class="cg-badge cg-badge-gap">! PPT gap</span>';
    if (status === "exempt") return '<span class="cg-badge">○ PPT exempt</span>';
    return '<span class="cg-badge muted">· Unmapped</span>';
  }

  function testBadgeHtml(cov, count) {
    const suffix = count ? ` (${int(count)})` : "";
    if (cov === "vectors") return `<span class="cg-badge cg-badge-good">▣ Test vectors${suffix}</span>`;
    if (cov === "tested") return `<span class="cg-badge">✓ Tested${suffix}</span>`;
    return '<span class="cg-badge muted">Untested</span>';
  }

  function assumptionStatusBadgeHtml(n) {
    if (n.tier !== "assumption") return "";
    const st = n.assumptionStatus || "standard";
    const cls = st === "novel" ? "cg-badge-novel" : st === "standard" ? "cg-badge-assump" : "";
    const loc = n.locatorVerified === false
      ? ' <span class="cg-badge cg-badge-gap">Locator unverified</span>'
      : n.locatorVerified === true && st === "standard"
        ? ' <span class="cg-badge cg-badge-good">✓ Locator verified</span>'
        : "";
    return `<span class="cg-badge ${cls}">${esc(st)}</span>${loc}`;
  }

  // Precompute lowercase search text per node.
  const searchHay = new Map();
  NODES.forEach((n) => {
    const resText = (n.results || []).map((r) => `${r.id} ${r.title} ${(r.citations || []).join(" ")}`).join(" ");
    const hay = [
      n.id, n.title, n.shortTitle, n.category, n.primaryModule,
      (n.modules || []).join(" "),
      (n.standardTags || []).join(" "),
      n.assumptionName, n.assumptionFull, n.assumptionSource, n.docstring,
      resText,
    ].join(" ").toLowerCase();
    searchHay.set(n.id, hay);
  });

  function bfsNodes(startId, adjMap, maxNodes = NODES.length + 1) {
    const visited = new Set();
    const dist = new Map([[startId, 0]]);
    const queue = [startId];
    let head = 0;
    while (head < queue.length && visited.size < maxNodes) {
      const cur = queue[head++];
      const d = dist.get(cur);
      const edges = adjMap.get(cur) || [];
      for (let i = 0; i < edges.length; i++) {
        const nxt = adjMap === fwdAcyclic || adjMap === fwdAll ? edges[i].target : edges[i].source;
        if (!dist.has(nxt)) {
          dist.set(nxt, d + 1);
          visited.add(nxt);
          queue.push(nxt);
        }
      }
    }
    return { set: visited, dist };
  }

  // ---- Summary KPI Tiles -------------------------------------------------------------------
  function renderTiles() {
    const el = document.getElementById("cg-tiles");
    if (!el) return;
    const ac = S.assumptionCounts || {};
    const pc = S.pptCounts || {};
    const tc = S.testCounts || {};
    const tiers = S.tierCounts || {};
    const compCount = (tiers.primitive || 0) + (tiers.protocol || 0) + (tiers.standard || 0);
    const stdTagsList = [];
    const seenStdTag = new Set();
    STANDARDS.forEach((s) => {
      (s.standardTags || []).forEach((tag) => {
        if (!seenStdTag.has(tag)) {
          seenStdTag.add(tag);
          stdTagsList.push(tag);
        }
      });
    });
    const stdNote = stdTagsList.length
      ? stdTagsList.slice(0, 6).join(", ") + (stdTagsList.length > 6 ? "…" : "")
      : "No standards tagged";
    const unvNote = ac.locatorUnverified ? ` · ${int(ac.locatorUnverified)} unverified` : "";
    const tiles = [
      {
        label: "Crypto components",
        value: int(compCount),
        delta: `<b>${int(S.totalCryptoModules || 0)}</b> Lean modules`,
        note: `${int(tiers.primitive || 0)} primitives · ${int(tiers.protocol || 0)} protocols · ${int(tiers.standard || 0)} standards`,
      },
      {
        label: "Named hardness assumptions",
        value: int(ac.total || 0),
        delta: `<b>${int(ac.standard || 0)}</b> standard · <b>${int(ac.novel || 0)}</b> novel`,
        note: `${int(ac.vocabulary || 0)} vocabulary · ${int(ac.locatorVerified || 0)}/${int(ac.standard || 0)} standard locators verified${unvNote}`,
      },
      {
        label: "Standards & specs",
        value: int(S.standardsCount || 0),
        delta: `<b>${int(S.registeredResultsCount || 0)}</b> registered crypto results`,
        note: stdNote,
      },
      {
        label: "PPT reduction certification",
        value: int(pc.certified || 0),
        delta: `<b>${int(pc.baselineViaCertified || 0)}</b> via certified · <b>${int(pc.baselineGap || 0)}</b> gaps`,
        note: `${int(pc.directCertifiedModules || 0)} directly certified modules · ${int(pc.baselineExempt || 0)} exempt`,
      },
      {
        label: "Test & vector coverage",
        value: int(tc.nodesWithVectors || 0),
        delta: `<b>${int((tc.nodesWithVectors || 0) + (tc.nodesTested || 0))}</b> tested components`,
        note: `${int(tc.vectorTestFiles || 0)} vector suites · ${int(tc.totalTestFiles || 0)} crypto test files`,
      },
      {
        label: "Directed graph edges",
        value: int(S.totalEdges || 0),
        delta: `<b>${int(S.totalCryptoImportEdges || 0)}</b> raw module imports`,
        note: "Assumes, PPT reduction & condensed module-import paths",
      },
    ];
    el.innerHTML = tiles.map((t) =>
      `<div class="card tile">` +
      `<div class="label">${esc(t.label)}</div>` +
      `<div class="value num">${t.value}</div>` +
      `<div class="delta">${t.delta}</div>` +
      `<div class="note">${esc(t.note)}</div>` +
      `</div>`
    ).join("");
  }

  // ---- Application State -------------------------------------------------------------------
  const state = {
    q: "",
    tier: "all",
    ppt: "all",
    tests: "all",
    astatus: new Set(["standard", "novel"]),
    view: "dag", // "dag" | "table"
    focus: true,
    vertical: false,
    selected: null,
    sortCol: "tier",
    sortDesc: true,
    panX: 0,
    panY: 0,
    zoom: 1,
  };

  // DOM refs
  const qInput = document.getElementById("cg-q");
  const pptSel = document.getElementById("cg-ppt");
  const testsSel = document.getElementById("cg-tests");
  const tierGroup = document.getElementById("cg-tier");
  const astatusGroup = document.getElementById("cg-astatus");
  const jumpRow = document.getElementById("cg-standards-jump");
  const viewToggle = document.getElementById("cg-view-toggle");
  const focusToggle = document.getElementById("cg-focus-toggle");
  const dirToggle = document.getElementById("cg-dir-toggle");
  const clearBtn = document.getElementById("cg-clear-btn");
  const countEl = document.getElementById("cg-count");
  const bannerEl = document.getElementById("cg-banner");
  const dagWrap = document.getElementById("cg-dag-wrap");
  const svgEl = document.getElementById("cg-svg");
  const tableWrap = document.getElementById("cg-table-wrap");
  const detailEl = document.getElementById("cg-detail");

  const VALID_TIERS = new Set(["all", "standards_protocols", "standard", "protocol", "primitive", "assumption"]);
  const VALID_PPTS = new Set(["all", "certified", "gap", "exempt", "unmapped"]);
  const VALID_TESTS = new Set(["all", "vectors", "tested", "untested"]);
  const VALID_ASTATUS = new Set(["standard", "novel", "vocabulary"]);

  function syncHash() {
    const astatusKey = [...state.astatus].sort().join(",");
    const astatusParam = astatusKey === "novel,standard"
      ? ""
      : state.astatus.size === 0
        ? "none"
        : astatusKey;
    V.setHash({
      node: state.selected || "",
      q: state.q,
      tier: state.tier === "all" ? "" : state.tier,
      ppt: state.ppt === "all" ? "" : state.ppt,
      tests: state.tests === "all" ? "" : state.tests,
      astatus: astatusParam,
      view: state.view === "dag" ? "" : state.view,
      focus: state.focus ? "" : "0",
      dir: state.vertical ? "tb" : "",
    });
  }

  function restoreHash() {
    const h = V.getHash();
    state.q = "";
    state.tier = "all";
    state.ppt = "all";
    state.tests = "all";
    state.astatus = new Set(["standard", "novel"]);
    state.view = "dag";
    state.focus = true;
    state.vertical = false;
    state.selected = null;

    if (typeof h.q === "string" && h.q) state.q = h.q;
    if (h.tier && VALID_TIERS.has(h.tier)) state.tier = h.tier;
    if (h.ppt && VALID_PPTS.has(h.ppt)) state.ppt = h.ppt;
    if (h.tests && VALID_TESTS.has(h.tests)) state.tests = h.tests;
    if (typeof h.astatus === "string" && h.astatus) {
      if (h.astatus === "none") {
        state.astatus = new Set();
      } else {
        const parsed = h.astatus.split(",").filter((t) => VALID_ASTATUS.has(t));
        if (parsed.length) state.astatus = new Set(parsed);
      }
    }
    if (h.view === "table") state.view = "table";
    if (h.focus === "0") state.focus = false;
    if (h.dir === "tb") state.vertical = true;
    if (h.node && nodeById.has(h.node)) {
      state.selected = h.node;
      const selNode = nodeById.get(h.node);
      if (selNode.tier === "assumption" && selNode.assumptionStatus) {
        state.astatus.add(selNode.assumptionStatus);
      }
    }
    qInput.value = state.q;
    pptSel.value = state.ppt;
    testsSel.value = state.tests;
  }

  function syncControlsUi() {
    tierGroup.querySelectorAll("button[data-tier]").forEach((b) => {
      b.setAttribute("aria-pressed", String(b.dataset.tier === state.tier));
    });
    astatusGroup.querySelectorAll("button[data-astatus]").forEach((b) => {
      b.setAttribute("aria-pressed", String(state.astatus.has(b.dataset.astatus)));
    });
    viewToggle.setAttribute("aria-pressed", String(state.view === "table"));
    viewToggle.textContent = state.view === "table" ? "Show as DAG" : "Show as table";
    focusToggle.setAttribute("aria-pressed", String(state.focus));
    dirToggle.setAttribute("aria-pressed", String(state.vertical));
    dirToggle.textContent = state.vertical ? "Left → Right" : "Top → Bottom";
  }

  // ---- Standards Quick-Jump Strip ----------------------------------------------------------
  function renderStandardsJump() {
    if (!jumpRow || !STANDARDS.length) return;
    const featured = STANDARDS.slice(0, 14);
    jumpRow.innerHTML =
      '<span class="cg-jump-label">Jump to standard:</span>' +
      featured.map((s) => {
        const active = state.selected === s.nodeId;
        return `<button type="button" class="chip" data-jump="${esc(s.nodeId)}" aria-pressed="${active}">` +
          `<span class="cg-swatch" style="background:var(--s4);margin-right:5px"></span>${esc(s.title)}` +
          (s.transitiveAssumptions && s.transitiveAssumptions.length
            ? ` <span class="muted num" style="margin-left:4px">${int(s.transitiveAssumptions.length)}A</span>`
            : "") +
          `</button>`;
      }).join("");
    jumpRow.querySelectorAll("button[data-jump]").forEach((btn) => {
      btn.onclick = () => {
        selectNode(btn.dataset.jump, true);
      };
    });
  }

  // ---- Filtering ---------------------------------------------------------------------------
  function nodeMatches(n) {
    if (state.tier === "standards_protocols") {
      if (n.tier !== "standard" && n.tier !== "protocol") return false;
    } else if (state.tier !== "all" && n.tier !== state.tier) {
      return false;
    }
    const terms = state.q.trim().toLowerCase().split(/\s+/).filter(Boolean);
    if (n.tier === "assumption") {
      if (state.selected !== n.id && !state.astatus.has(n.assumptionStatus)) {
        return false;
      }
    }
    if (state.ppt !== "all" && n.pptStatus !== state.ppt) return false;
    if (state.tests !== "all" && n.testCoverage !== state.tests) return false;
    if (terms.length) {
      const hay = searchHay.get(n.id) || "";
      for (let i = 0; i < terms.length; i++) {
        if (!hay.includes(terms[i])) return false;
      }
    }
    return true;
  }

  function importanceScore(n) {
    const stdBonus = n.tier === "standard" ? 200 : n.tier === "protocol" ? 40 : 0;
    const resBonus = (n.results ? n.results.length : 0) * 18;
    const vecBonus = n.testCoverage === "vectors" ? 25 : 0;
    const witBonus = (n.witnessIds ? n.witnessIds.length : 0) * 15;
    const deg = (n.inDegree || 0) + (n.outDegree || 0);
    const vocabPen = n.assumptionStatus === "vocabulary" ? -500 : 0;
    return stdBonus + resBonus + vecBonus + witBonus + deg * 2 + (n.moduleCount || 0) + vocabPen;
  }

  // ---- Layered SVG DAG Builder -------------------------------------------------------------
  let currentSvgW = 960;
  let currentSvgH = 620;

  function applyViewportTransform() {
    const rootG = svgEl.querySelector("g#cg-root");
    if (!rootG) return;
    rootG.setAttribute("transform", `translate(${state.panX.toFixed(1)},${state.panY.toFixed(1)}) scale(${state.zoom.toFixed(3)})`);
  }

  function fitViewport() {
    const rect = dagWrap.getBoundingClientRect();
    const vw = Math.max(320, rect.width || 720);
    const vh = Math.max(320, rect.height || 620);
    const scale = Math.min(1.15, Math.min((vw - 24) / Math.max(1, currentSvgW), (vh - 24) / Math.max(1, currentSvgH)));
    state.zoom = Math.max(0.25, scale);
    state.panX = (vw - currentSvgW * state.zoom) / 2;
    state.panY = Math.max(12, (vh - currentSvgH * state.zoom) / 2);
    applyViewportTransform();
  }

  function selectSubgraphForDag(filteredNodes) {
    const filteredIds = new Set(filteredNodes.map((n) => n.id));
    let displayNodes = [];
    let hiSet = null;
    let note = "";

    if (state.selected && nodeById.has(state.selected) && state.focus) {
      const sel = nodeById.get(state.selected);
      const up = bfsNodes(sel.id, revAcyclic);
      const down = bfsNodes(sel.id, fwdAcyclic);
      const exactSet = sel.tier !== "assumption"
        ? new Set([
            ...(sel.directAssumptions || []),
            ...(Array.isArray(sel.exactAssumptions) ? sel.exactAssumptions : []),
          ])
        : null;
      const coneIds = new Set([sel.id, ...up.set, ...down.set]);
      if (exactSet) {
        exactSet.forEach((aid) => coneIds.add(aid));
      }

      // Respect assumptionStatus chip filters and exact module-level assumption cone.
      const keepInCone = (id) => {
        if (id === sel.id) return true;
        const nd = nodeById.get(id);
        if (!nd) return false;
        if (nd.tier === "assumption") {
          if (exactSet && !exactSet.has(id)) return false;
          if (!state.astatus.has(nd.assumptionStatus)) return false;
        } else if (sel.tier === "assumption") {
          // For an assumption node, restrict downstream components to those truly referencing it.
          const hasExact = Array.isArray(nd.exactAssumptions) && nd.exactAssumptions.includes(sel.id);
          const hasDirect = Array.isArray(nd.directAssumptions) && nd.directAssumptions.includes(sel.id);
          if (!hasExact && !hasDirect) return false;
        }
        return true;
      };

      const buckets = { assumption: [], primitive: [], protocol: [], standard: [] };
      const keptCone = new Set();
      coneIds.forEach((id) => {
        if (!keepInCone(id)) return;
        keptCone.add(id);
        const nd = nodeById.get(id);
        const d = id === sel.id ? 0 : Math.min(up.dist.get(id) ?? 99, down.dist.get(id) ?? 99);
        buckets[nd.tier].push({ node: nd, dist: d });
      });

      const CAP_PER_TIER = 14;
      let omitted = 0;
      ["assumption", "primitive", "protocol", "standard"].forEach((t) => {
        const arr = buckets[t];
        arr.sort((a, b) => {
          if (a.node.id === sel.id) return -1;
          if (b.node.id === sel.id) return 1;
          return (a.dist - b.dist) || (importanceScore(b.node) - importanceScore(a.node)) || a.node.title.localeCompare(b.node.title);
        });
        if (arr.length > CAP_PER_TIER) {
          omitted += arr.length - CAP_PER_TIER;
          displayNodes.push(...arr.slice(0, CAP_PER_TIER).map((x) => x.node));
        } else {
          displayNodes.push(...arr.map((x) => x.node));
        }
      });
      hiSet = keptCone;
      const upAssumpCount = buckets.assumption.filter((x) => x.node.id !== sel.id).length;
      const downCount = [...keptCone].filter((id) => id !== sel.id && down.set.has(id)).length;
      note = `Focus cone for "${sel.title}": ${int(upAssumpCount)} upstream assumptions, ${int(buckets.primitive.length + buckets.protocol.length + buckets.standard.length)} components, ${int(downCount)} downstream dependents.` +
        (omitted > 0 ? ` Showing top ${int(displayNodes.length)} nodes (${int(omitted)} more in detail panel or Table view).` : "");
    } else {
      // Overview mode: pick top-connected matching nodes per tier + include key connected neighbors so paths render cleanly.
      const buckets = { assumption: [], primitive: [], protocol: [], standard: [] };
      filteredNodes.forEach((n) => {
        if (buckets[n.tier]) buckets[n.tier].push(n);
      });
      const CAP = 12;
      let omitted = 0;
      ["assumption", "primitive", "protocol", "standard"].forEach((t) => {
        const arr = buckets[t].slice().sort((a, b) => importanceScore(b) - importanceScore(a) || a.title.localeCompare(b.title));
        if (arr.length > CAP) {
          omitted += arr.length - CAP;
          displayNodes.push(...arr.slice(0, CAP));
        } else {
          displayNodes.push(...arr);
        }
      });
      if (state.selected && nodeById.has(state.selected)) {
        const sel = nodeById.get(state.selected);
        if (!displayNodes.some((n) => n.id === sel.id)) displayNodes.push(sel);
        const up = bfsNodes(sel.id, revAcyclic);
        const down = bfsNodes(sel.id, fwdAcyclic);
        hiSet = new Set([sel.id, ...up.set, ...down.set]);
      }
      if (omitted > 0) {
        note = `Overview DAG showing ${int(displayNodes.length)} highest-impact nodes of ${int(filteredIds.size)} matching (${int(omitted)} more — search, click any node to focus its reduction cone, or switch to Table view).`;
      }
    }

    const displaySet = new Set(displayNodes.map((n) => n.id));
    const displayEdges = EDGES.filter((e) => e.acyclic !== false && displaySet.has(e.source) && displaySet.has(e.target));
    if (state.selected && nodeById.has(state.selected) && state.focus) {
      const sel = nodeById.get(state.selected);
      const hasOut = new Set(displayEdges.map((e) => e.source));
      const hasIn = new Set(displayEdges.map((e) => e.target));
      // Include cycle-broken back-edges inside focus mode if needed to keep nodes connected.
      EDGES.forEach((e) => {
        if (e.acyclic === false && displaySet.has(e.source) && displaySet.has(e.target)) {
          if (!hasOut.has(e.source) || !hasIn.has(e.target)) {
            displayEdges.push(e);
            hasOut.add(e.source);
            hasIn.add(e.target);
          }
        }
      });
      // Ensure exact assumptions shown in focus mode never float disconnected when an
      // intermediate component was capped or connected only via a back-edge.
      if (sel.tier !== "assumption") {
        displayNodes.forEach((nd) => {
          if (nd.tier === "assumption" && !hasOut.has(nd.id)) {
            displayEdges.push({ source: nd.id, target: sel.id, kind: "transitive", synthetic: true });
            hasOut.add(nd.id);
          }
        });
      }
    }
    return { displayNodes, displayEdges, hiSet, note };
  }

  function renderDag(filteredNodes) {
    const { displayNodes, displayEdges, hiSet, note } = selectSubgraphForDag(filteredNodes);
    if (note) {
      bannerEl.hidden = false;
      bannerEl.innerHTML = `<span>${esc(note)}</span>` +
        (state.selected ? `<button type="button" class="bk-clear-btn" id="cg-banner-clear">Show overview</button>` : "");
      const bc = document.getElementById("cg-banner-clear");
      if (bc) bc.onclick = () => selectNode(null, true);
    } else {
      bannerEl.hidden = true;
    }

    if (!displayNodes.length) {
      svgEl.innerHTML = `<text x="50%" y="50%" text-anchor="middle" fill="var(--muted)" font-size="14">No matching nodes for current filters.</text>`;
      return;
    }

    const tiersPresent = ["assumption", "primitive", "protocol", "standard"].filter(
      (t) => displayNodes.some((n) => n.tier === t)
    );
    const byTier = new Map(tiersPresent.map((t) => [t, []]));
    displayNodes.forEach((n) => byTier.get(n.tier).push(n));
    byTier.forEach((arr) => {
      arr.sort((a, b) => {
        if (a.id === state.selected) return -1;
        if (b.id === state.selected) return 1;
        return importanceScore(b) - importanceScore(a) || a.title.localeCompare(b.title);
      });
    });

    const vertical = state.vertical;
    const NW = 196;
    const NH = 46;
    const GAP_ITEM = 10;
    const GAP_LAYER = vertical ? 84 : 88;
    const PAD_X = 28;
    const PAD_Y = 36;

    const pos = new Map();
    let totalW = 0;
    let totalH = 0;

    if (!vertical) {
      const maxColCount = Math.max(...tiersPresent.map((t) => byTier.get(t).length), 1);
      totalW = PAD_X * 2 + tiersPresent.length * NW + Math.max(0, tiersPresent.length - 1) * GAP_LAYER;
      totalH = Math.max(260, PAD_Y + 24 + maxColCount * NH + Math.max(0, maxColCount - 1) * GAP_ITEM + PAD_Y);

      tiersPresent.forEach((t, colIdx) => {
        const arr = byTier.get(t);
        const x = PAD_X + colIdx * (NW + GAP_LAYER);
        const colH = arr.length * NH + Math.max(0, arr.length - 1) * GAP_ITEM;
        const yStart = PAD_Y + 22 + Math.max(0, (totalH - PAD_Y * 2 - 22 - colH) / 2);
        arr.forEach((n, rowIdx) => {
          pos.set(n.id, { x, y: yStart + rowIdx * (NH + GAP_ITEM) });
        });
      });
    } else {
      const maxRowCount = Math.max(...tiersPresent.map((t) => byTier.get(t).length), 1);
      totalW = Math.max(640, PAD_X * 2 + maxRowCount * NW + Math.max(0, maxRowCount - 1) * GAP_ITEM);
      totalH = PAD_Y * 2 + tiersPresent.length * (NH + 20) + Math.max(0, tiersPresent.length - 1) * GAP_LAYER;

      tiersPresent.forEach((t, rowLayer) => {
        const arr = byTier.get(t);
        const y = PAD_Y + 22 + rowLayer * (NH + 20 + GAP_LAYER);
        const rowW = arr.length * NW + Math.max(0, arr.length - 1) * GAP_ITEM;
        const xStart = PAD_X + Math.max(0, (totalW - PAD_X * 2 - rowW) / 2);
        arr.forEach((n, colIdx) => {
          pos.set(n.id, { x: xStart + colIdx * (NW + GAP_ITEM), y });
        });
      });
    }

    currentSvgW = totalW;
    currentSvgH = totalH;

    // Column/Row headers
    let headersSvg = "";
    tiersPresent.forEach((t, idx) => {
      const cnt = byTier.get(t).length;
      if (!vertical) {
        const hx = PAD_X + idx * (NW + GAP_LAYER) + NW / 2;
        headersSvg += `<text x="${hx}" y="22" text-anchor="middle" font-size="11.5" font-weight="700" fill="var(--ink2)" letter-spacing="0.03em">${esc(TIER_SHORT[t].toUpperCase())} (${int(cnt)})</text>`;
      } else {
        const hy = PAD_Y + idx * (NH + 20 + GAP_LAYER) + 12;
        headersSvg += `<text x="${PAD_X}" y="${hy}" font-size="11.5" font-weight="700" fill="var(--ink2)" letter-spacing="0.03em">${esc(TIER_SHORT[t].toUpperCase())} (${int(cnt)})</text>`;
      }
    });

    // Edges
    let edgesSvg = "";
    displayEdges.forEach((e) => {
      const p0 = pos.get(e.source);
      const p1 = pos.get(e.target);
      if (!p0 || !p1) return;
      const isHi = hiSet && hiSet.has(e.source) && hiSet.has(e.target);
      const isDim = hiSet && !isHi;
      let stroke = "var(--axis)";
      let marker = "url(#cg-arr-imp)";
      let dash = "";
      if (e.kind === "reduction-gap") {
        stroke = "var(--critical)";
        marker = "url(#cg-arr-gap)";
      } else if (e.kind === "reduction") {
        stroke = "var(--good)";
        marker = "url(#cg-arr-red)";
      } else if (e.kind === "assumes" || e.kind === "transitive") {
        stroke = "var(--s7)";
        marker = "url(#cg-arr-ass)";
        dash = e.kind === "transitive" ? ' stroke-dasharray="2 4"' : ' stroke-dasharray="4 3"';
      }

      let d = "";
      if (!vertical) {
        const y0 = p0.y + NH / 2;
        const y1 = p1.y + NH / 2;
        if (Math.abs(p0.x - p1.x) < 2) {
          // Same-tier edge: arc subtly to the right
          const x0 = p0.x + NW;
          const arcX = x0 + 26;
          d = `M${x0.toFixed(1)},${y0.toFixed(1)} C${arcX.toFixed(1)},${y0.toFixed(1)} ${arcX.toFixed(1)},${y1.toFixed(1)} ${(p1.x + NW + 2).toFixed(1)},${y1.toFixed(1)}`;
        } else if (p0.x < p1.x) {
          const x0 = p0.x + NW;
          const x1 = p1.x - 4;
          const dx = Math.max(28, Math.abs(x1 - x0) * 0.45);
          d = `M${x0.toFixed(1)},${y0.toFixed(1)} C${(x0 + dx).toFixed(1)},${y0.toFixed(1)} ${(x1 - dx).toFixed(1)},${y1.toFixed(1)} ${x1.toFixed(1)},${y1.toFixed(1)}`;
        } else {
          const x0 = p0.x;
          const x1 = p1.x + NW + 4;
          const dx = Math.max(28, Math.abs(x1 - x0) * 0.45);
          d = `M${x0.toFixed(1)},${y0.toFixed(1)} C${(x0 - dx).toFixed(1)},${y0.toFixed(1)} ${(x1 + dx).toFixed(1)},${y1.toFixed(1)} ${x1.toFixed(1)},${y1.toFixed(1)}`;
        }
      } else {
        const x0 = p0.x + NW / 2;
        const x1 = p1.x + NW / 2;
        if (Math.abs(p0.y - p1.y) < 2) {
          const y0 = p0.y + NH;
          const arcY = y0 + 24;
          d = `M${x0.toFixed(1)},${y0.toFixed(1)} C${x0.toFixed(1)},${arcY.toFixed(1)} ${x1.toFixed(1)},${arcY.toFixed(1)} ${x1.toFixed(1)},${(p1.y + NH + 2).toFixed(1)}`;
        } else if (p0.y < p1.y) {
          const y0 = p0.y + NH;
          const y1 = p1.y - 4;
          const dy = Math.max(24, Math.abs(y1 - y0) * 0.45);
          d = `M${x0.toFixed(1)},${y0.toFixed(1)} C${x0.toFixed(1)},${(y0 + dy).toFixed(1)} ${x1.toFixed(1)},${(y1 - dy).toFixed(1)} ${x1.toFixed(1)},${y1.toFixed(1)}`;
        } else {
          const y0 = p0.y;
          const y1 = p1.y + NH + 4;
          const dy = Math.max(24, Math.abs(y1 - y0) * 0.45);
          d = `M${x0.toFixed(1)},${y0.toFixed(1)} C${x0.toFixed(1)},${(y0 - dy).toFixed(1)} ${x1.toFixed(1)},${(y1 + dy).toFixed(1)} ${x1.toFixed(1)},${y1.toFixed(1)}`;
        }
      }
      const cls = `cg-edge${isHi ? " cg-hi" : ""}${isDim ? " cg-dim" : ""}`;
      edgesSvg += `<path class="${cls}" d="${d}" stroke="${stroke}" stroke-width="${isHi ? 1.8 : 1.15}" stroke-opacity="${isHi ? 0.9 : 0.48}"${dash} marker-end="${marker}"/>`;
    });

    // Nodes
    let nodesSvg = "";
    displayNodes.forEach((n) => {
      const p = pos.get(n.id);
      if (!p) return;
      const isSel = state.selected === n.id;
      const isDim = hiSet && !hiSet.has(n.id);
      const cls = `cg-node${isSel ? " cg-selected" : ""}${isDim ? " cg-dim" : ""}`;
      const col = tierColor(n);

      // Compact metadata line inside node card
      let sub = "";
      if (n.tier === "assumption") {
        const st = n.assumptionStatus || "standard";
        const loc = n.locatorVerified === false
          ? " · !loc"
          : (n.locatorVerified === true && st === "standard" ? " · ✓loc" : "");
        sub = `${st}${loc} · ${int(n.outDegree)} deps`;
      } else {
        const pptTok = n.pptStatus === "certified" ? "✓PPT" : n.pptStatus === "gap" ? "!GAP" : n.pptStatus === "exempt" ? "○EX" : "·";
        const vecTok = n.testCoverage === "vectors" ? "▣Vec" : n.testCoverage === "tested" ? "✓Test" : "—";
        sub = `${int(n.moduleCount)}m · ${pptTok} · ${vecTok}`;
      }
      const subColor = n.pptStatus === "gap" ? "var(--critical)" : "var(--muted)";

      const locTip = n.locatorVerified === false
        ? " (locator unverified)"
        : (n.locatorVerified === true && n.assumptionStatus === "standard" ? " (locator verified)" : "");
      const tipLines = [
        n.title,
        `${TIER_LABEL[n.tier]} · ${n.category}`,
        n.tier === "assumption"
          ? `Status: ${n.assumptionStatus}${locTip}`
          : `PPT: ${n.pptStatus} · Tests: ${n.testCoverage} (${int(n.testCount || 0)}) · Modules: ${int(n.moduleCount)}`,
        n.docstring ? n.docstring.slice(0, 140) : "",
        "Click to inspect reduction cone",
      ].filter(Boolean).join("\n");

      nodesSvg +=
        `<g class="${cls}" data-id="${esc(n.id)}" tabindex="0" role="button" aria-label="${esc(n.title)}" data-tip="${esc(tipLines).replace(/\n/g, "&#10;")}">` +
        `<rect class="cg-box" x="${p.x.toFixed(1)}" y="${p.y.toFixed(1)}" width="${NW}" height="${NH}" rx="6" fill="${isSel ? "var(--raised)" : "var(--surface)"}" stroke="${isSel ? "var(--focus)" : "var(--line)"}" stroke-width="${isSel ? 2.4 : 1}"/>` +
        `<rect x="${p.x.toFixed(1)}" y="${p.y.toFixed(1)}" width="5" height="${NH}" rx="2" fill="${col}"/>` +
        `<text x="${(p.x + 11).toFixed(1)}" y="${(p.y + 19).toFixed(1)}" font-size="11.5" font-weight="${isSel ? 700 : 600}" fill="var(--ink)">${esc(n.shortTitle || n.title)}</text>` +
        `<text x="${(p.x + 11).toFixed(1)}" y="${(p.y + 35).toFixed(1)}" font-size="10" fill="${subColor}">${esc(sub)}</text>` +
        `</g>`;
    });

    svgEl.innerHTML =
      `<defs>` +
      `<marker id="cg-arr-imp" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="5.5" markerHeight="5.5" orient="auto"><path d="M0,1 L7,4 L0,7 Z" fill="var(--axis)"/></marker>` +
      `<marker id="cg-arr-ass" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="5.5" markerHeight="5.5" orient="auto"><path d="M0,1 L7,4 L0,7 Z" fill="var(--s7)"/></marker>` +
      `<marker id="cg-arr-red" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,1 L7,4 L0,7 Z" fill="var(--good)"/></marker>` +
      `<marker id="cg-arr-gap" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,1 L7,4 L0,7 Z" fill="var(--critical)"/></marker>` +
      `</defs>` +
      `<g id="cg-root">${headersSvg}${edgesSvg}${nodesSvg}</g>`;

    svgEl.querySelectorAll("g.cg-node").forEach((g) => {
      g.addEventListener("click", (ev) => {
        ev.stopPropagation();
        selectNode(g.dataset.id, true);
      });
      g.addEventListener("keydown", (ev) => {
        if (ev.key === "Enter" || ev.key === " ") {
          ev.preventDefault();
          selectNode(g.dataset.id, true);
        }
      });
    });

    fitViewport();
  }

  // ---- Accessible Tabular View -------------------------------------------------------------
  function renderTable(filteredNodes) {
    bannerEl.hidden = true;
    const cols = [
      ["title", "Node", false],
      ["tier", "Tier", false],
      ["pptStatus", "PPT status", false],
      ["testCoverage", "Tests", false],
      ["assumptions", "Direct A", true],
      ["moduleCount", "Modules", true],
      ["outDegree", "Dependents", true],
    ];
    const dir = state.sortDesc ? -1 : 1;
    const sorted = filteredNodes.slice().sort((a, b) => {
      let va, vb;
      if (state.sortCol === "tier") {
        va = TIER_ORDER[a.tier] ?? 0;
        vb = TIER_ORDER[b.tier] ?? 0;
      } else if (state.sortCol === "assumptions") {
        va = (a.directAssumptions || []).length;
        vb = (b.directAssumptions || []).length;
      } else if (state.sortCol === "title" || state.sortCol === "pptStatus" || state.sortCol === "testCoverage") {
        va = String(a[state.sortCol] || "").toLowerCase();
        vb = String(b[state.sortCol] || "").toLowerCase();
      } else {
        va = a[state.sortCol] || 0;
        vb = b[state.sortCol] || 0;
      }
      return (va < vb ? -1 : va > vb ? 1 : 0) * dir || a.title.localeCompare(b.title);
    });

    const limit = 400;
    const head = `<thead><tr>${cols.map(([c, lbl, r]) =>
      `<th scope="col" class="sortable${r ? " r" : ""}" data-col="${c}" aria-sort="${state.sortCol === c ? (state.sortDesc ? "descending" : "ascending") : "none"}">${esc(lbl)}${state.sortCol === c ? (state.sortDesc ? " ↓" : " ↑") : ""}</th>`
    ).join("")}</tr></thead>`;

    const body = sorted.slice(0, limit).map((n) => {
      const sel = state.selected === n.id;
      return `<tr data-id="${esc(n.id)}" aria-selected="${sel}">` +
        `<td class="name"><div><span class="cg-swatch" style="background:${tierColor(n)};margin-right:6px;vertical-align:-1px"></span><strong>${esc(n.title)}</strong></div>` +
        (n.primaryModule ? `<div class="small muted"><code>${esc(n.primaryModule)}</code></div>` : "") +
        `</td>` +
        `<td>${esc(TIER_LABEL[n.tier])}${n.tier === "assumption" ? ` <span class="small muted">(${esc(n.assumptionStatus)})</span>` : ""}</td>` +
        `<td>${pptBadgeHtml(n.pptStatus)}</td>` +
        `<td>${testBadgeHtml(n.testCoverage, n.testCount)}</td>` +
        `<td class="r">${int((n.directAssumptions || []).length)}</td>` +
        `<td class="r">${int(n.moduleCount || 0)}</td>` +
        `<td class="r">${int(n.outDegree || 0)}</td>` +
        `</tr>`;
    }).join("");

    const footerNote = sorted.length > limit
      ? `<p class="small muted" style="padding:8px 10px;margin:0">Showing first ${int(limit)} of ${int(sorted.length)} matching nodes. Refine search or filters to narrow.</p>`
      : "";
    tableWrap.innerHTML = `<table>${head}<tbody>${body}</tbody></table>${footerNote}`;

    tableWrap.querySelectorAll("th.sortable").forEach((th) => {
      th.onclick = () => {
        const c = th.dataset.col;
        if (state.sortCol === c) state.sortDesc = !state.sortDesc;
        else { state.sortCol = c; state.sortDesc = c !== "title"; }
        render(false);
      };
    });
    tableWrap.querySelectorAll("tbody tr").forEach((tr) => {
      tr.onclick = () => selectNode(tr.dataset.id, true);
    });
  }

  // ---- Side Detail Panel -------------------------------------------------------------------
  function renderDetail() {
    if (!state.selected || !nodeById.has(state.selected)) {
      const topStandards = STANDARDS.slice(0, 8);
      detailEl.innerHTML =
        `<h3>Select a node to inspect</h3>` +
        `<p class="small">Click any standard, protocol, primitive, or hardness assumption in the DAG or table to inspect its full transitive assumption cone, PPT reduction certificates, registered results, and test-vector coverage.</p>` +
        `<div class="section-title">Featured standards &amp; specs</div>` +
        `<div class="cg-chip-list">` +
        topStandards.map((s) =>
          `<button type="button" class="cg-node-chip" data-hop="${esc(s.nodeId)}">` +
          `<span class="cg-swatch" style="background:var(--s4)"></span>${esc(s.title)}` +
          `</button>`
        ).join("") +
        `</div>` +
        `<div class="section-title">Core hardness assumptions</div>` +
        `<div class="cg-chip-list">` +
        NODES.filter((n) => n.tier === "assumption" && n.assumptionStatus !== "vocabulary")
          .sort((a, b) => (b.outDegree || 0) - (a.outDegree || 0))
          .slice(0, 10)
          .map((a) =>
            `<button type="button" class="cg-node-chip" data-hop="${esc(a.id)}">` +
            `<span class="cg-swatch" style="background:${tierColor(a)}"></span>${esc(a.shortTitle)} <span class="muted">(${int(a.outDegree)})</span>` +
            `</button>`
          ).join("") +
        `</div>`;
      wireDetailHops();
      return;
    }

    const n = nodeById.get(state.selected);
    const down = bfsNodes(n.id, fwdAcyclic);

    const directAssumps = (n.directAssumptions || []).map((id) => nodeById.get(id)).filter(Boolean);
    const directSet = new Set(n.directAssumptions || []);
    const exactList = n.tier !== "assumption" && Array.isArray(n.exactAssumptions)
      ? n.exactAssumptions
      : [];
    const transAssumps = exactList
      .filter((id) => !directSet.has(id))
      .map((id) => nodeById.get(id))
      .filter((x) => x && x.tier === "assumption")
      .sort((a, b) => (a.assumptionStatus === "vocabulary") - (b.assumptionStatus === "vocabulary") || a.title.localeCompare(b.title));

    const directUpComps = (revAll.get(n.id) || [])
      .map((e) => nodeById.get(e.source))
      .filter((x) => x && x.tier !== "assumption");
    const directDownNodes = (fwdAll.get(n.id) || [])
      .map((e) => nodeById.get(e.target))
      .filter(Boolean);
    const transDownStandards = (
      n.tier === "assumption"
        ? NODES.filter((x) =>
            (x.tier === "standard" || x.tier === "protocol") &&
            ((x.exactAssumptions && x.exactAssumptions.includes(n.id)) ||
              (x.directAssumptions && x.directAssumptions.includes(n.id)))
          )
        : [...down.set]
            .map((id) => nodeById.get(id))
            .filter((x) => x && (x.tier === "standard" || x.tier === "protocol"))
    ).sort((a, b) => (TIER_ORDER[b.tier] - TIER_ORDER[a.tier]) || a.title.localeCompare(b.title));

    // Badges
    const tierCls = n.tier === "standard" ? "cg-badge-std" : n.tier === "protocol" ? "cg-badge-proto" : n.tier === "primitive" ? "cg-badge-prim" : "cg-badge-assump";
    const badges = [
      `<span class="cg-badge ${tierCls}">${esc(TIER_LABEL[n.tier])}</span>`,
      ...(n.standardTags || []).map((t) => `<span class="cg-badge cg-badge-std">${esc(t)}</span>`),
      assumptionStatusBadgeHtml(n),
      n.tier !== "assumption" ? pptBadgeHtml(n.pptStatus) : "",
      testBadgeHtml(n.testCoverage, n.testCount),
    ].filter(Boolean).join("");

    // Primary links
    const links = [];
    if (n.primaryModule) {
      links.push(`<a href="${esc(V.apiModule(n.primaryModule))}">API docs</a>`);
      links.push(`<a href="modules.html#m=${encodeURIComponent(n.primaryModule)}">Module explorer</a>`);
    }
    if (n.primaryPath) {
      links.push(`<a href="${esc(V.source(n.primaryPath))}">Source</a>`);
    }
    if (n.tier === "assumption" && n.assumptionLine) {
      links.push(`<a href="${esc(V.source("manual/programs-crypto-and-probability/assumptions.md", n.assumptionLine))}">assumptions.md:L${int(n.assumptionLine)}</a>`);
    }
    if (n.nonvacuityFile) {
      links.push(`<a href="${esc(V.source(n.nonvacuityFile))}">Nonvacuity test</a>`);
    }

    // Docstring / assumption details
    let descHtml = "";
    if (n.tier === "assumption") {
      descHtml += `<p class="small" style="margin:6px 0"><code>${esc(n.assumptionFull)}</code> · ${esc(n.category)}</p>`;
      if (n.assumptionSource) {
        descHtml += `<div class="section-title">Source definition</div><p class="small" style="margin:0">${esc(n.assumptionSource)}</p>`;
      }
      if (n.assumptionDeviations) {
        descHtml += `<div class="section-title">Deviations or relation</div><p class="small" style="margin:0">${esc(n.assumptionDeviations)}</p>`;
      }
      if (n.nonvacuityFile || n.nonvacuityDecl) {
        descHtml += `<div class="section-title">Nonvacuity witness</div><p class="small" style="margin:0">` +
          (n.nonvacuityFile ? `<a href="${esc(V.source(n.nonvacuityFile))}"><code>${esc(n.nonvacuityFile)}</code></a> ` : "") +
          (n.nonvacuityDecl ? `<code>${esc(n.nonvacuityDecl)}</code>` : "") + `</p>`;
      }
    } else if (n.docstring) {
      descHtml += `<p class="small" style="margin:6px 0">${esc(n.docstring)}</p>`;
    }

    // PPT Certification section
    const ps = n.pptStats || {};
    const wits = (n.witnessIds || []).map((id) => WITNESSES[id]).filter(Boolean);
    let pptHtml = `<div class="section-title">PPT reduction certification</div>` +
      `<div class="stats" style="margin:6px 0 8px">` +
      `<div class="stat"><div class="v num">${int(ps.directModules || 0)}</div><div class="l">Direct cert mods</div></div>` +
      `<div class="stat"><div class="v num">${int(ps.viaCertified || 0)}</div><div class="l">Via certified</div></div>` +
      `<div class="stat"><div class="v num" style="color:${(ps.gap || 0) > 0 ? "var(--critical)" : "inherit"}">${int(ps.gap || 0)}</div><div class="l">Gaps</div></div>` +
      `<div class="stat"><div class="v num">${int(ps.exempt || 0)}</div><div class="l">Exempt</div></div>` +
      `</div>`;
    if (wits.length) {
      pptHtml += wits.map((w) => {
        const kCls = w.kind === "gap" ? "cg-badge-gap" : w.kind === "via_certified_program" ? "cg-badge-good" : "";
        return `<div class="cg-witness">` +
          `<div class="cg-witness-head"><code>${esc(w.declaration)}</code><span class="cg-badge ${kCls}">${esc(w.kind)}</span></div>` +
          `<div class="cg-witness-meta">` +
          (w.program ? `<div>Program: <code>${esc(w.program)}</code></div>` : "") +
          (w.certificate ? `<div>Certificate: <code>${esc(w.certificate)}</code></div>` : "") +
          (w.headline ? `<div>Headline: <code>${esc(w.headline)}</code></div>` : "") +
          (w.module ? `<div>Module: <a href="${esc(V.source(w.module))}"><code>${esc(w.module)}</code></a></div>` : "") +
          `</div>` +
          (w.why ? `<details><summary>Audit note</summary><p class="small" style="margin:4px 0 0">${esc(w.why)}</p></details>` : "") +
          `</div>`;
      }).join("");
    } else if ((ps.directModules || 0) > 0) {
      pptHtml += `<p class="small muted" style="margin:0">Directly certified by probabilistic PPT witness theorems in ${int(ps.directModules)} Lean module(s); no uncertified baseline entries.</p>`;
    } else {
      pptHtml += `<p class="small muted" style="margin:0">No baseline reduction witness entries recorded for this node.</p>`;
    }
    if ((ps.polyTimeModules || 0) > 0) {
      pptHtml += `<p class="small muted" style="margin:4px 0 0">Deterministic polynomial-time bounds in ${int(ps.polyTimeModules)} module(s) (tracked separately from probabilistic PPT reduction certificates).</p>`;
    }

    // Upstream assumptions
    const renderChips = (list, limit = 24) => {
      if (!list.length) return '<p class="empty" style="margin:0">None.</p>';
      return '<div class="cg-chip-list">' +
        list.slice(0, limit).map((item) =>
          `<button type="button" class="cg-node-chip" data-hop="${esc(item.id)}">` +
          `<span class="cg-swatch" style="background:${tierColor(item)}"></span>${esc(item.shortTitle || item.title)}` +
          `</button>`
        ).join("") +
        (list.length > limit ? `<span class="small muted" style="align-self:center">+${int(list.length - limit)} more</span>` : "") +
        "</div>";
    };

    let assumpSection = "";
    if (n.tier !== "assumption") {
      assumpSection += `<div class="section-title">Direct assumptions (${int(directAssumps.length)})</div>${renderChips(directAssumps, 20)}`;
      assumpSection += `<div class="section-title">Transitive upstream assumptions (${int(transAssumps.length)})</div>${renderChips(transAssumps, 20)}`;
      assumpSection += `<div class="section-title">Direct upstream components (${int(directUpComps.length)})</div>${renderChips(directUpComps, 16)}`;
    }

    // Downstream dependents
    let downSection = `<div class="section-title">Direct downstream dependents (${int(directDownNodes.length)})</div>${renderChips(directDownNodes, 20)}`;
    if (transDownStandards.length) {
      downSection += `<div class="section-title">Transitive dependent protocols &amp; standards (${int(transDownStandards.length)})</div>${renderChips(transDownStandards, 20)}`;
    }

    // Registered results
    const results = n.results || [];
    let resultsHtml = `<div class="section-title">Registered results (${int(results.length)})</div>`;
    if (results.length) {
      resultsHtml += results.slice(0, 12).map((r) =>
        `<div class="cg-list-item">` +
        `<div><a href="results.html#r=${encodeURIComponent(r.id)}"><strong>${esc(r.title)}</strong></a></div>` +
        `<div class="small muted">${r.citations && r.citations.length ? esc(r.citations.join(", ")) + " · " : ""}` +
        `<a href="${esc(V.source(r.registryFile, r.registryLine))}"><code>${esc(r.id)}</code></a></div>` +
        `</div>`
      ).join("");
      if (results.length > 12) {
        resultsHtml += `<p class="small muted">+${int(results.length - 12)} more registered results</p>`;
      }
    } else {
      resultsHtml += '<p class="empty" style="margin:0">No registered crypto results directly linked.</p>';
    }

    // Tests & test vectors
    const tests = n.tests || [];
    let testsHtml = `<div class="section-title">Tests &amp; test vectors (${int(n.testCount || tests.length)})</div>`;
    if (tests.length) {
      testsHtml += tests.map((t) => {
        const tBadge = t.kind === "vector" ? '<span class="cg-badge cg-badge-good">vector</span>'
          : t.kind === "security" ? '<span class="cg-badge cg-badge-assump">security</span>'
            : t.kind === "decide" ? '<span class="cg-badge">decide</span>'
              : '<span class="cg-badge muted">unit</span>';
        const shortName = t.path.replace(/^CslibFrontierTests\/Crypto\//, "");
        return `<div class="cg-list-item" style="display:flex;justify-content:space-between;gap:8px;align-items:center">` +
          `<a href="${esc(V.source(t.path))}"><code>${esc(shortName)}</code></a>${tBadge}</div>`;
      }).join("");
      if ((n.testCount || 0) > tests.length) {
        testsHtml += `<p class="small muted">+${int(n.testCount - tests.length)} more test files</p>`;
      }
    } else {
      testsHtml += '<p class="empty" style="margin:0">No direct test suite mapped.</p>';
    }

    // Constituent Lean modules
    const mods = n.modules || [];
    let modsHtml = "";
    if (mods.length) {
      const modLinks = mods.slice(0, 12).map((m) =>
        `<div class="cg-list-item" style="display:flex;justify-content:space-between;gap:8px">` +
        `<a href="${esc(V.apiModule(m))}"><code>${esc(m)}</code></a>` +
        `<a class="small" href="${esc(V.source("CslibFrontier/" + m.replace(/\./g, "/") + ".lean"))}">src</a></div>`
      ).join("");
      modsHtml = `<div class="section-title">Lean modules (${int(mods.length)})</div>` + modLinks +
        (mods.length > 12
          ? `<details style="margin-top:6px"><summary class="small" style="cursor:pointer;color:var(--link)">Show all ${int(mods.length)} modules</summary>` +
            mods.slice(12).map((m) =>
              `<div class="cg-list-item"><a href="${esc(V.apiModule(m))}"><code>${esc(m)}</code></a></div>`
            ).join("") + `</details>`
          : "");
    }

    detailEl.innerHTML =
      `<h2 style="margin:0 0 4px;font-size:18px;line-height:1.25">${esc(n.title)}</h2>` +
      `<div class="cg-badges">${badges}</div>` +
      (links.length ? `<div class="links">${links.join("")}</div>` : "") +
      descHtml +
      pptHtml +
      assumpSection +
      downSection +
      resultsHtml +
      testsHtml +
      modsHtml;

    wireDetailHops();
  }

  function wireDetailHops() {
    detailEl.querySelectorAll("[data-hop]").forEach((btn) => {
      btn.onclick = () => selectNode(btn.dataset.hop, true);
    });
  }

  function selectNode(id, updateUrl = true) {
    state.selected = id && nodeById.has(id) ? id : null;
    if (state.selected) {
      const nd = nodeById.get(state.selected);
      if (nd.tier === "assumption" && nd.assumptionStatus) {
        state.astatus.add(nd.assumptionStatus);
      }
    }
    syncControlsUi();
    renderStandardsJump();
    render(updateUrl);
  }

  function render(updateUrl = false) {
    const filtered = NODES.filter(nodeMatches);
    countEl.textContent = `${int(filtered.length)} of ${int(NODES.length)} nodes matching`;

    if (state.view === "table") {
      dagWrap.hidden = true;
      tableWrap.hidden = false;
      renderTable(filtered);
    } else {
      dagWrap.hidden = false;
      tableWrap.hidden = true;
      renderDag(filtered);
    }
    renderDetail();
    if (updateUrl) syncHash();
  }

  // ---- Pan & Zoom Handlers -----------------------------------------------------------------
  let dragging = false;
  let dragStartX = 0;
  let dragStartY = 0;
  let panStartX = 0;
  let panStartY = 0;

  dagWrap.addEventListener("pointerdown", (ev) => {
    if (ev.target.closest("g.cg-node, button")) return;
    dragging = true;
    dragStartX = ev.clientX;
    dragStartY = ev.clientY;
    panStartX = state.panX;
    panStartY = state.panY;
    dagWrap.setPointerCapture(ev.pointerId);
  });
  dagWrap.addEventListener("pointermove", (ev) => {
    if (!dragging) return;
    state.panX = panStartX + (ev.clientX - dragStartX);
    state.panY = panStartY + (ev.clientY - dragStartY);
    applyViewportTransform();
  });
  const endDrag = () => { dragging = false; };
  dagWrap.addEventListener("pointerup", endDrag);
  dagWrap.addEventListener("pointercancel", endDrag);

  dagWrap.addEventListener("wheel", (ev) => {
    ev.preventDefault();
    const rect = dagWrap.getBoundingClientRect();
    const mx = ev.clientX - rect.left;
    const my = ev.clientY - rect.top;
    const factor = ev.deltaY < 0 ? 1.12 : 1 / 1.12;
    const nextZoom = Math.max(0.2, Math.min(2.8, state.zoom * factor));
    const ratio = nextZoom / state.zoom;
    state.panX = mx - (mx - state.panX) * ratio;
    state.panY = my - (my - state.panY) * ratio;
    state.zoom = nextZoom;
    applyViewportTransform();
  }, { passive: false });

  function zoomAtCenter(factor) {
    const rect = dagWrap.getBoundingClientRect();
    const cx = (rect.width || 720) / 2;
    const cy = (rect.height || 620) / 2;
    const nextZoom = Math.max(0.2, Math.min(2.8, state.zoom * factor));
    const ratio = nextZoom / state.zoom;
    state.panX = cx - (cx - state.panX) * ratio;
    state.panY = cy - (cy - state.panY) * ratio;
    state.zoom = nextZoom;
    applyViewportTransform();
  }

  document.getElementById("cg-zoom-in").onclick = () => zoomAtCenter(1.2);
  document.getElementById("cg-zoom-out").onclick = () => zoomAtCenter(1 / 1.2);
  document.getElementById("cg-zoom-fit").onclick = () => fitViewport();

  // ---- Control Event Wiring ----------------------------------------------------------------
  qInput.addEventListener("input", () => {
    state.q = qInput.value;
    render(true);
  });
  pptSel.addEventListener("change", () => {
    state.ppt = pptSel.value;
    render(true);
  });
  testsSel.addEventListener("change", () => {
    state.tests = testsSel.value;
    render(true);
  });
  tierGroup.querySelectorAll("button[data-tier]").forEach((btn) => {
    btn.onclick = () => {
      state.tier = btn.dataset.tier;
      syncControlsUi();
      render(true);
    };
  });
  astatusGroup.querySelectorAll("button[data-astatus]").forEach((btn) => {
    btn.onclick = () => {
      const k = btn.dataset.astatus;
      if (state.astatus.has(k)) state.astatus.delete(k);
      else state.astatus.add(k);
      syncControlsUi();
      render(true);
    };
  });
  viewToggle.onclick = () => {
    state.view = state.view === "dag" ? "table" : "dag";
    syncControlsUi();
    render(true);
  };
  focusToggle.onclick = () => {
    state.focus = !state.focus;
    syncControlsUi();
    render(true);
  };
  dirToggle.onclick = () => {
    state.vertical = !state.vertical;
    syncControlsUi();
    render(true);
  };
  clearBtn.onclick = () => {
    state.selected = null;
    state.q = "";
    qInput.value = "";
    state.tier = "all";
    state.ppt = "all";
    pptSel.value = "all";
    state.tests = "all";
    testsSel.value = "all";
    state.astatus = new Set(["standard", "novel"]);
    syncControlsUi();
    renderStandardsJump();
    render(true);
  };

  window.addEventListener("hashchange", () => {
    restoreHash();
    syncControlsUi();
    renderStandardsJump();
    render(false);
  });
  let resizeTimer;
  window.addEventListener("resize", () => {
    clearTimeout(resizeTimer);
    resizeTimer = setTimeout(() => {
      if (state.view === "dag") fitViewport();
    }, 120);
  });

  // ---- Init --------------------------------------------------------------------------------
  renderTiles();
  restoreHash();
  syncControlsUi();
  renderStandardsJump();
  render(false);
})();
