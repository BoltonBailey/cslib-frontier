// Interactive Complexity Zoo: coupled SVG Hasse diagram, proof/literature derivation drawer,
// cell filters, class search, and URL-hash state. Zero external dependencies.
"use strict";

(() => {
  const dataEl = document.getElementById("zoo-data");
  if (!dataEl) return;
  const DATA = JSON.parse(dataEl.textContent);
  const TABS = Object.fromEntries(DATA.tabs.map((t) => [t.id, t]));

  // Colorblind-safe categorical palette harmonized with tools/viz/site/viz.css.
  const FAMILY_COLOR = {
    space: "#1baf7a",
    time: "#2a78d6",
    rand: "#00838f",
    nondet: "#eb6834",
    interactive: "#d55181",
    ph: "#6250d6",
    counting: "#c98500",
    quantum: "#7b52ab",
    high: "#c93838",
    circuit: "#2a78d6",
    search: "#1baf7a",
    algebraic: "#6250d6",
  };

  const STATUS_INFO = {
    proved: ["Direct theorem in CslibFrontier", "proved"],
    eq: ["Proved class equality (=)", "proved"],
    chained: ["Proved by chaining library theorems", "chained"],
    refuted: ["Direct proved separation / non-inclusion", "refuted"],
    refuted_chained: ["Propagated proved non-inclusion", "refuted"],
    known: ["Known in literature — open formalization target", "known"],
    false: ["Known non-inclusion — open formalization target", "false"],
    open: ["Open problem in complexity theory", "open"],
  };

  const state = { tab: "all", filter: "all", q: "", cls: "", cell: "" };

  const has = (obj, k) => obj != null && Object.hasOwn(obj, k);

  const esc = (s) =>
    String(s).replace(/[&<>"']/g, (c) =>
      ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c])
    );

  function parseHash() {
    const out = {};
    location.hash.slice(1).split("&").filter(Boolean).forEach((part) => {
      const i = part.indexOf("=");
      const k = i < 0 ? part : part.slice(0, i);
      const v = i < 0 ? "" : part.slice(i + 1);
      try {
        out[decodeURIComponent(k)] = decodeURIComponent(v);
      } catch (_e) { /* ignore malformed encoding */ }
    });
    return out;
  }

  function writeHash() {
    const pairs = [];
    if (state.tab && state.tab !== "uniform") pairs.push(["tab", state.tab]);
    else if (state.cell || state.cls || state.filter !== "all" || state.q) pairs.push(["tab", state.tab]);
    if (state.cell) pairs.push(["cell", state.cell]);
    else if (state.cls) pairs.push(["cls", state.cls]);
    if (state.filter && state.filter !== "all") pairs.push(["filter", state.filter]);
    if (state.q) pairs.push(["q", state.q]);
    const qs = pairs.map(([k, v]) => `${encodeURIComponent(k)}=${encodeURIComponent(v)}`).join("&");
    history.replaceState(null, "", qs ? "#" + qs : location.pathname + location.search);
  }

  // ---- Hasse diagram layout & SVG rendering -----------------------------------------------
  const hasseIndex = {};

  function renderHasse(tab) {
    const host = document.getElementById(`hasse-${tab.id}`);
    const famHost = document.getElementById(`fam-${tab.id}`);
    if (!host) return;
    const { clusters, edges, separations } = tab.hasse;
    const maxRank = Math.max(0, ...clusters.map((c) => c.rank));
    const byRank = Array.from({ length: maxRank + 1 }, () => []);
    clusters.forEach((c) => byRank[c.rank].push(c));

    // Two-pass barycenter ordering to reduce edge crossings.
    const posInLayer = {};
    byRank.forEach((row) => row.forEach((c, i) => { posInLayer[c.id] = i; }));
    for (let iter = 0; iter < 4; iter++) {
      for (let r = 1; r <= maxRank; r++) {
        byRank[r].sort((a, b) => bary(a.id, edges, "to", "from", posInLayer)
          - bary(b.id, edges, "to", "from", posInLayer));
        byRank[r].forEach((c, i) => { posInLayer[c.id] = i; });
      }
      for (let r = maxRank - 1; r >= 0; r--) {
        byRank[r].sort((a, b) => bary(a.id, edges, "from", "to", posInLayer)
          - bary(b.id, edges, "from", "to", posInLayer));
        byRank[r].forEach((c, i) => { posInLayer[c.id] = i; });
      }
    }

    const maxCols = Math.max(1, ...byRank.map((r) => r.length));
    const W = Math.max(680, maxCols * 155 + 140);
    const rowGap = maxRank >= 10 ? 50 : 58;
    const padY = 30;
    const H = maxRank * rowGap + padY * 2;
    const coords = {};
    const memberToCluster = {};

    byRank.forEach((row, r) => {
      const y = H - padY - r * rowGap; // bottom = smallest rank, top = largest rank
      const usable = W - 130;
      row.forEach((c, i) => {
        const label = c.members.join(" = ");
        const w = Math.max(62, label.length * 7.6 + 22);
        const x = 65 + ((i + 0.5) / row.length) * usable;
        coords[c.id] = { x, y, w, h: 26, label, cluster: c };
        c.members.forEach((m) => { memberToCluster[m] = c.id; });
      });
    });

    let svg = `<svg viewBox="0 0 ${W} ${H}" xmlns="http://www.w3.org/2000/svg">`;
    svg += `<defs>
      <marker id="arr-solid-${tab.id}" viewBox="0 0 10 8" refX="9" refY="4" markerWidth="6" markerHeight="5" orient="auto">
        <path d="M0,0 L10,4 L0,8 z" fill="#1b8a5a"/></marker>
      <marker id="arr-dash-${tab.id}" viewBox="0 0 10 8" refX="9" refY="4" markerWidth="6" markerHeight="5" orient="auto">
        <path d="M0,0 L10,4 L0,8 z" fill="#c27d0e"/></marker>
      <marker id="arr-sep-${tab.id}" viewBox="0 0 10 8" refX="9" refY="4" markerWidth="6" markerHeight="5" orient="auto">
        <path d="M0,0 L10,4 L0,8 z" fill="#c93838"/></marker>
    </defs>`;

    // Minimal proved strict separation arcs rendered softly along the right margin when non-adjacent.
    separations.forEach((sp, idx) => {
      const a = coords[sp.low], b = coords[sp.high];
      if (!a || !b) return;
      const directCover = edges.some((e) => e.from === sp.low && e.to === sp.high);
      if (directCover) return;
      const bow = W - 26 - (idx % 3) * 14;
      const d = `M${(a.x + a.w / 2).toFixed(1)},${a.y.toFixed(1)} ` +
        `C${bow},${a.y.toFixed(1)} ${bow},${b.y.toFixed(1)} ${(b.x + b.w / 2).toFixed(1)},${b.y.toFixed(1)}`;
      svg += `<path class="h-edge h-sep" data-from="${esc(sp.high)}" data-to="${esc(sp.low)}" ` +
        `data-u="${esc(sp.low)}" data-v="${esc(sp.high)}" d="${d}" fill="none" ` +
        `stroke="#c93838" stroke-width="1.6" stroke-dasharray="3,3" opacity="0.72">` +
        `<title>${esc(sp.low)} ⊊ ${esc(sp.high)} (proved strict separation — click for proof)</title></path>`;
    });

    // Cover edges.
    edges.forEach((e) => {
      const a = coords[e.from], b = coords[e.to];
      if (!a || !b) return;
      const y1 = a.y - a.h / 2, y2 = b.y + b.h / 2;
      const midY = (y1 + y2) / 2;
      const d = `M${a.x.toFixed(1)},${y1.toFixed(1)} C${a.x.toFixed(1)},${midY.toFixed(1)} ` +
        `${b.x.toFixed(1)},${midY.toFixed(1)} ${b.x.toFixed(1)},${y2.toFixed(1)}`;
      const isSep = e.sep === "proved";
      const isKnown = e.status === "known";
      const stroke = isSep ? "#c93838" : isKnown ? "#c27d0e" : "#1b8a5a";
      const dash = isKnown ? ' stroke-dasharray="5,4"' : "";
      const marker = isSep ? `arr-sep-${tab.id}` : isKnown ? `arr-dash-${tab.id}` : `arr-solid-${tab.id}`;
      const width = isSep ? "2.3" : e.status === "direct" ? "1.9" : "1.6";
      const tip = isSep
        ? `${e.cellFrom} ⊊ ${e.cellTo} (proved strict separation)`
        : isKnown
          ? `${e.cellFrom} ⊆ ${e.cellTo} (known in literature, open target)`
          : `${e.cellFrom} ⊆ ${e.cellTo} (${e.status === "direct" ? "direct theorem" : "chained theorems"})`;
      svg += `<path class="h-edge" data-from="${esc(e.cellFrom)}" data-to="${esc(e.cellTo)}" ` +
        `data-u="${esc(e.from)}" data-v="${esc(e.to)}" d="${d}" fill="none" ` +
        `stroke="${stroke}" stroke-width="${width}"${dash} marker-end="url(#${marker})">` +
        `<title>${esc(tip)} — click to inspect</title></path>`;
    });

    // Nodes.
    clusters.forEach((c) => {
      const p = coords[c.id];
      const col = FAMILY_COLOR[c.family] || "#2a78d6";
      const eqDash = c.members.length > 1 && !c.eqProved ? ' stroke-dasharray="4,2"' : "";
      const titleText = c.members.map((m) => `${m}: ${tab.classes[m].desc}`).join(" | ") +
        (c.members.length > 1
          ? (c.eqProved ? " (equality proved in library)" : " (equality known, partial in library)")
          : "");
      svg += `<g class="h-node" tabindex="0" role="button" data-cluster="${esc(c.id)}" ` +
        `data-primary="${esc(c.members[0])}" aria-label="${esc(p.label)}">` +
        `<title>${esc(titleText)}</title>` +
        `<rect x="${(p.x - p.w / 2).toFixed(1)}" y="${(p.y - p.h / 2).toFixed(1)}" ` +
        `width="${p.w.toFixed(1)}" height="${p.h}" rx="7" fill="${col}" fill-opacity="0.16" ` +
        `stroke="${col}" stroke-width="1.6"${eqDash}/>` +
        `<text x="${p.x.toFixed(1)}" y="${(p.y + 4.5).toFixed(1)}" text-anchor="middle" ` +
        `font-size="12" font-weight="650" fill="currentColor">${esc(p.label)}</text></g>`;
    });

    svg += "</svg>";
    host.innerHTML = svg;
    hasseIndex[tab.id] = { host, memberToCluster, clusters };

    // Family legend chips for this tab.
    if (famHost) {
      const seen = [];
      clusters.forEach((c) => { if (!seen.includes(c.family)) seen.push(c.family); });
      famHost.innerHTML = seen.map((f) =>
        `<span class="zoo-fam-chip"><span class="zoo-fam-dot" style="background:${FAMILY_COLOR[f] || "#2a78d6"}"></span>` +
        `${esc(DATA.familyLabels[f] || f)}</span>`
      ).join("");
    }

    host.querySelectorAll(".h-node").forEach((g) => {
      const cls = g.dataset.primary;
      g.addEventListener("mouseenter", () => { if (!state.cls) highlightCone(tab.id, cls); });
      g.addEventListener("mouseleave", () => { if (!state.cls) clearCone(tab.id); });
      g.addEventListener("click", () => selectClass(tab.id, cls));
      g.addEventListener("keydown", (ev) => {
        if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); selectClass(tab.id, cls); }
      });
    });

    host.querySelectorAll(".h-edge").forEach((p) => {
      p.addEventListener("click", (ev) => {
        ev.stopPropagation();
        selectCell(tab.id, p.dataset.from, p.dataset.to);
      });
    });
  }

  function bary(id, edges, selfKey, otherKey, pos) {
    const nbrs = edges.filter((e) => e[selfKey] === id).map((e) => pos[e[otherKey]] ?? 0);
    return nbrs.length ? nbrs.reduce((s, v) => s + v, 0) / nbrs.length : (pos[id] ?? 0);
  }

  function highlightCone(tabId, cls) {
    const tab = has(TABS, tabId) ? TABS[tabId] : null;
    const h = has(hasseIndex, tabId) ? hasseIndex[tabId] : null;
    if (!tab || !h || !has(tab.classes, cls)) return;
    const info = tab.classes[cls];
    const active = new Set([cls, ...info.up, ...info.down]);
    const activeClusters = new Set([...active].map((m) => h.memberToCluster[m]));
    const selfCluster = h.memberToCluster[cls];
    h.host.classList.add("dimmed");
    h.host.querySelectorAll(".h-node").forEach((g) => {
      const cid = g.dataset.cluster;
      g.classList.toggle("hi", activeClusters.has(cid));
      g.classList.toggle("selected", cid === selfCluster);
    });
    h.host.querySelectorAll(".h-edge").forEach((e) => {
      e.classList.toggle("hi", activeClusters.has(e.dataset.u) && activeClusters.has(e.dataset.v));
    });
    const table = document.querySelector(`table.grid[data-grid="${tabId}"]`);
    if (table) {
      table.querySelectorAll("th[data-cls]").forEach((th) => {
        th.classList.toggle("cone-hi", th.dataset.cls === cls);
      });
    }
  }

  function clearCone(tabId) {
    const h = has(hasseIndex, tabId) ? hasseIndex[tabId] : null;
    if (h) {
      h.host.classList.remove("dimmed");
      h.host.querySelectorAll(".hi,.selected").forEach((el) => el.classList.remove("hi", "selected"));
    }
    const table = document.querySelector(`table.grid[data-grid="${tabId}"]`);
    if (table) table.querySelectorAll("th.cone-hi").forEach((th) => th.classList.remove("cone-hi"));
  }

  // ---- Proof & derivation drawer ----------------------------------------------------------
  const drawer = document.getElementById("zoo-drawer");

  function renderLibStep(st) {
    const stmt = `<strong>${esc(st.lhs)} ${esc(st.rel)} ${esc(st.rhs)}</strong>` +
      (st.stated ? ` <span class="zoo-sub">(from ${esc(st.stated)})</span>` : "");
    const link = st.href
      ? `<a href="${esc(st.href)}"><code>${esc(st.decl)}</code></a>`
      : st.decl ? `<code>${esc(st.decl)}</code>` : "";
    const aux = st.auxHref
      ? ` + <a href="${esc(st.auxHref)}"><code>${esc(st.auxDecl)}</code></a>` : "";
    return `<li>${stmt}${link ? `<br/>${link}${aux}` : ""}</li>`;
  }

  function renderLitStep(st) {
    const stmt = `<strong>${esc(st.lhs)} ${esc(st.rel)} ${esc(st.rhs)}</strong>`;
    if (st.kind === "complement") {
      const sub = st.via && st.via.length
        ? `<ol class="zoo-steps">${st.via.map(renderLitStep).join("")}</ol>` : "";
      return `<li>${stmt} — by complement of <code>${esc(st.from)}</code> (${esc(st.why)})` +
        `${st.source ? `; ${esc(st.source)}` : ""}${sub}</li>`;
    }
    const stated = st.stated ? ` (from ${esc(st.stated)})` : "";
    return `<li>${stmt}${stated} — <span>${esc(st.source || "")}</span></li>`;
  }

  function renderNonBlock(non, isLib) {
    const stepFn = isLib ? renderLibStep : renderLitStep;
    let html = `<p class="zoo-sub">Propagated from base separation <strong>${esc(non.z)} ⊄ ${esc(non.y)}</strong>:</p>`;
    html += `<ol class="zoo-steps">${stepFn(non.base)}</ol>`;
    if (non.left && non.left.length) {
      html += `<p class="zoo-sub">Lower inclusion <strong>${esc(non.z)} ⊆ ${esc(non.left[non.left.length - 1].rhs)}</strong> (${non.left.length} step${non.left.length === 1 ? "" : "s"}):</p>`;
      html += `<ol class="zoo-steps">${non.left.map(stepFn).join("")}</ol>`;
    }
    if (non.right && non.right.length) {
      html += `<p class="zoo-sub">Upper inclusion <strong>${esc(non.right[0].lhs)} ⊆ ${esc(non.y)}</strong> (${non.right.length} step${non.right.length === 1 ? "" : "s"}):</p>`;
      html += `<ol class="zoo-steps">${non.right.map(stepFn).join("")}</ol>`;
    }
    if ((non.left && non.left.length) || (non.right && non.right.length)) {
      const a = non.left && non.left.length ? non.left[non.left.length - 1].rhs : non.z;
      const b = non.right && non.right.length ? non.right[0].lhs : non.y;
      html += `<p class="zoo-sub">If <code>${esc(a)} ⊆ ${esc(b)}</code> held, chaining would yield ` +
        `<code>${esc(non.z)} ⊆ ${esc(non.y)}</code>, contradicting <code>${esc(non.z)} ⊄ ${esc(non.y)}</code>.</p>`;
    }
    return html;
  }

  function openCellDrawer(tabId, a, b) {
    const tab = has(TABS, tabId) ? TABS[tabId] : null;
    if (!tab || !drawer) return;
    const key = `${a}:${b}`;
    const cell = has(tab.cells, key) ? tab.cells[key] : null;
    if (!cell) return;
    const [label, css] = STATUS_INFO[cell.s] || [cell.s, "open"];
    const relSym = cell.s === "eq" ? "=" : (cell.s === "refuted" || cell.s === "refuted_chained" || cell.s === "false")
      ? "⊄" : cell.s === "open" ? "⊆?" : "⊆";
    let body = `<div class="zoo-drawer-head"><h3>${esc(a)} ${relSym} ${esc(b)}</h3>` +
      `<button type="button" class="zoo-drawer-close" aria-label="Close drawer">✕</button></div>` +
      `<div class="zoo-badge ${css}">${esc(cell.m)} · ${esc(label)}</div>`;

    if (cell.chain) {
      body += `<p class="zoo-sub">Forward proof <strong>${esc(a)} ⊆ ${esc(b)}</strong> (${cell.chain.length} step${cell.chain.length === 1 ? "" : "s"}):</p>` +
        `<ol class="zoo-steps">${cell.chain.map(renderLibStep).join("")}</ol>`;
      if (cell.rev) {
        body += `<p class="zoo-sub">Converse proof <strong>${esc(b)} ⊆ ${esc(a)}</strong> (${cell.rev.length} step${cell.rev.length === 1 ? "" : "s"}):</p>` +
          `<ol class="zoo-steps">${cell.rev.map(renderLibStep).join("")}</ol>`;
      } else if (cell.strict) {
        body += `<p class="zoo-sub">Strict inclusion (<code>${esc(a)} ⊊ ${esc(b)}</code>): ` +
          `<a href="#tab=${encodeURIComponent(tabId)}&cell=${encodeURIComponent(b + ":" + a)}" data-jump="${esc(b)}:${esc(a)}">inspect proved ${esc(b)} ⊄ ${esc(a)}</a>.</p>`;
      } else if (cell.litStrict) {
        body += `<p class="zoo-sub">Known strict in literature (<code>${esc(b)} ⊄ ${esc(a)}</code> not yet formalized): ` +
          `<a href="#tab=${encodeURIComponent(tabId)}&cell=${encodeURIComponent(b + ":" + a)}" data-jump="${esc(b)}:${esc(a)}">inspect literature separation</a>.</p>`;
      }
    } else if (cell.non) {
      body += renderNonBlock(cell.non, true);
    } else if (cell.litChain) {
      body += `<p class="zoo-sub">Unconditional literature derivation (${cell.litChain.length} step${cell.litChain.length === 1 ? "" : "s"}) — candidate formalization target:</p>` +
        `<ol class="zoo-steps">${cell.litChain.map(renderLitStep).join("")}</ol>`;
      if (cell.litEq) {
        body += `<p class="zoo-sub">In fact <strong>${esc(a)} = ${esc(b)}</strong> in the literature.</p>`;
      }
    } else if (cell.litNon) {
      body += renderNonBlock(cell.litNon, false);
    } else {
      body += `<p class="zoo-sub">Neither <code>${esc(a)} ⊆ ${esc(b)}</code> nor <code>${esc(a)} ⊄ ${esc(b)}</code> ` +
        `follows from known unconditional theorems in the literature layer.</p>`;
      if (cell.converse === "proved" || cell.converse === "known") {
        body += `<p class="zoo-sub">The converse <strong>${esc(b)} ⊆ ${esc(a)}</strong> is ${cell.converse === "proved" ? "proved in CslibFrontier" : "known in the literature"} — proving <code>${esc(a)} ⊆ ${esc(b)}</code> would collapse <code>${esc(a)} = ${esc(b)}</code>. ` +
          `<a href="#tab=${encodeURIComponent(tabId)}&cell=${encodeURIComponent(b + ":" + a)}" data-jump="${esc(b)}:${esc(a)}">Inspect ${esc(b)} ⊆ ${esc(a)}</a>.</p>`;
      } else if (cell.converse === "open") {
        body += `<p class="zoo-sub">The converse <code>${esc(b)} ⊆ ${esc(a)}</code> is also open (the two classes are conjectured or oracle-separated to be incomparable).</p>`;
      }
    }

    drawer.innerHTML = body;
    drawer.hidden = false;
    drawer.querySelector(".zoo-drawer-close").onclick = closeDrawer;
    drawer.querySelectorAll("[data-jump]").forEach((link) => {
      link.addEventListener("click", (ev) => {
        ev.preventDefault();
        const [ja, jb] = link.dataset.jump.split(":");
        selectCell(tabId, ja, jb);
      });
    });
  }

  function openClassDrawer(tabId, cls) {
    const tab = has(TABS, tabId) ? TABS[tabId] : null;
    if (!tab || !drawer || !has(tab.classes, cls)) return;
    const c = tab.classes[cls];
    const declHtml = c.href
      ? `<a href="${esc(c.href)}"><code>${esc(c.decl)}</code></a>`
      : c.decl ? `<code>${esc(c.decl)}</code>` : "";
    let body = `<div class="zoo-drawer-head"><h3>${esc(cls)}</h3>` +
      `<button type="button" class="zoo-drawer-close" aria-label="Close drawer">✕</button></div>` +
      `<div class="zoo-badge proved">${esc(c.familyLabel)}</div>` +
      `<p class="zoo-sub">${esc(c.desc)}</p>` +
      (declHtml ? `<p class="zoo-sub">API declaration: ${declHtml}</p>` : "") +
      (c.coClosed ? `<p class="zoo-sub">Complement: <strong>co-closed</strong> (${esc(c.coClosed)})</p>` : "") +
      (c.complement ? `<p class="zoo-sub">Complement class: <strong>${esc(c.complement)}</strong></p>` : "");
    body += `<p class="zoo-sub"><strong>Contains (${c.down.length}):</strong> ` +
      (c.down.length ? c.down.map(esc).join(", ") : "none in this grid") + `</p>`;
    body += `<p class="zoo-sub"><strong>Contained in (${c.up.length}):</strong> ` +
      (c.up.length ? c.up.map(esc).join(", ") : "none in this grid") + `</p>`;
    const unformUp = c.up.filter((x) => !c.provedUp.includes(x));
    if (unformUp.length) {
      body += `<p class="zoo-sub"><strong>Unformalized supersets (✓):</strong> ` +
        unformUp.map((x) => `<a href="#" data-jump="${esc(cls)}:${esc(x)}">${esc(x)}</a>`).join(", ") + `</p>`;
    }
    if (c.sepFrom.length) {
      body += `<p class="zoo-sub"><strong>Proved separations (✗/✗*):</strong> ${c.sepFrom.map(esc).join(", ")}</p>`;
    }
    drawer.innerHTML = body;
    drawer.hidden = false;
    drawer.querySelector(".zoo-drawer-close").onclick = closeDrawer;
    drawer.querySelectorAll("[data-jump]").forEach((link) => {
      link.addEventListener("click", (ev) => {
        ev.preventDefault();
        const [ja, jb] = link.dataset.jump.split(":");
        selectCell(tabId, ja, jb);
      });
    });
  }

  function closeDrawer() {
    if (drawer) drawer.hidden = true;
    state.cell = "";
    state.cls = "";
    document.querySelectorAll(".cell-selected").forEach((el) => el.classList.remove("cell-selected"));
    Object.keys(TABS).forEach(clearCone);
    writeHash();
  }

  // ---- Interactions & filtering -----------------------------------------------------------
  function setTab(tabId) {
    if (!has(TABS, tabId)) tabId = DATA.tabs[0].id;
    state.tab = tabId;
    document.querySelectorAll("[data-tab-btn]").forEach((btn) => {
      btn.setAttribute("aria-selected", String(btn.dataset.tabBtn === tabId));
    });
    document.querySelectorAll(".zoo-panel").forEach((sec) => {
      sec.hidden = sec.dataset.tab !== tabId;
    });
    applyFilters();
  }

  function matchesFilter(status, filter) {
    if (filter === "all" || status === "same") return true;
    if (filter === "proved") return ["proved", "eq", "chained", "refuted", "refuted_chained"].includes(status);
    if (filter === "open-targets") return status === "known" || status === "false";
    if (filter === "separations") return status === "refuted" || status === "refuted_chained" || status === "false";
    if (filter === "open") return status === "open";
    return true;
  }

  function applyFilters() {
    const tab = TABS[state.tab];
    if (!tab) return;
    const table = document.querySelector(`table.grid[data-grid="${tab.id}"]`);
    if (!table) return;
    const needle = state.q.trim().toLowerCase();
    const keep = new Set(
      tab.nodes.filter((n) => {
        if (!needle) return true;
        const m = tab.classes[n];
        return n.toLowerCase().includes(needle) ||
          (m.decl && m.decl.toLowerCase().includes(needle)) ||
          (m.desc && m.desc.toLowerCase().includes(needle)) ||
          (m.familyLabel && m.familyLabel.toLowerCase().includes(needle));
      })
    );
    table.querySelectorAll("tbody tr[data-row]").forEach((tr) => {
      tr.classList.toggle("row-hide", !keep.has(tr.dataset.row));
    });
    table.querySelectorAll("thead th[data-cls]").forEach((th) => {
      th.classList.toggle("col-hide", !keep.has(th.dataset.cls));
    });
    table.querySelectorAll("tbody td[data-a]").forEach((td) => {
      td.classList.toggle("col-hide", !keep.has(td.dataset.b));
      td.classList.toggle("cell-dim", !matchesFilter(td.dataset.status, state.filter));
    });
  }

  function selectCell(tabId, a, b) {
    if (state.tab !== tabId) setTab(tabId);
    const tab = has(TABS, tabId) ? TABS[tabId] : null;
    const key = `${a}:${b}`;
    if (!tab || a === b || !has(tab.cells, key)) return;
    state.cell = key;
    state.cls = "";
    clearCone(tabId);
    document.querySelectorAll(".cell-selected").forEach((el) => el.classList.remove("cell-selected"));
    const table = document.querySelector(`table.grid[data-grid="${tabId}"]`);
    if (table) {
      table.querySelectorAll("tbody td[data-a]").forEach((td) => {
        if (td.dataset.a === a && td.dataset.b === b) td.classList.add("cell-selected");
      });
    }
    openCellDrawer(tabId, a, b);
    writeHash();
  }

  function selectClass(tabId, cls, forceOpen = false) {
    if (state.tab !== tabId) setTab(tabId);
    const tab = has(TABS, tabId) ? TABS[tabId] : null;
    if (!tab || !has(tab.classes, cls)) return;
    if (!forceOpen && state.cls === cls) { closeDrawer(); return; }
    state.cls = cls;
    state.cell = "";
    document.querySelectorAll(".cell-selected").forEach((el) => el.classList.remove("cell-selected"));
    highlightCone(tabId, cls);
    openClassDrawer(tabId, cls);
    writeHash();
  }

  // ---- Wire DOM listeners -----------------------------------------------------------------
  DATA.tabs.forEach(renderHasse);

  document.querySelectorAll("[data-tab-btn]").forEach((btn) => {
    btn.addEventListener("click", () => {
      state.cell = "";
      state.cls = "";
      if (drawer) drawer.hidden = true;
      setTab(btn.dataset.tabBtn);
      writeHash();
    });
  });

  document.querySelectorAll("[data-filter]").forEach((btn) => {
    btn.addEventListener("click", () => {
      state.filter = btn.dataset.filter;
      document.querySelectorAll("[data-filter]").forEach((b) => {
        b.setAttribute("aria-pressed", String(b.dataset.filter === state.filter));
      });
      applyFilters();
      writeHash();
    });
  });

  const searchInput = document.getElementById("zoo-search");
  if (searchInput) {
    searchInput.addEventListener("input", () => {
      state.q = searchInput.value;
      applyFilters();
      writeHash();
    });
  }

  document.querySelectorAll("table.grid").forEach((table) => {
    const tabId = table.dataset.grid;
    table.addEventListener("click", (ev) => {
      const th = ev.target.closest("th[data-cls]");
      if (th) { selectClass(tabId, th.dataset.cls); return; }
      const td = ev.target.closest("td[data-a]");
      if (!td || td.dataset.status === "same") return;
      // Allow Ctrl/Cmd/middle-click on direct theorem links to jump straight to doc-gen4.
      if (ev.target.closest("a") && (ev.metaKey || ev.ctrlKey || ev.shiftKey || ev.button === 1)) return;
      ev.preventDefault();
      selectCell(tabId, td.dataset.a, td.dataset.b);
    });
  });

  document.addEventListener("keydown", (ev) => {
    if (ev.key === "Escape" && drawer && !drawer.hidden) closeDrawer();
  });

  // Restore state from URL hash.
  function applyHash() {
    const h = parseHash();
    const tabId = Object.hasOwn(TABS, h.tab) ? h.tab : DATA.tabs[0].id;
    state.filter = ["all", "proved", "open-targets", "separations", "open"].includes(h.filter)
      ? h.filter : "all";
    state.q = h.q || "";
    if (searchInput) searchInput.value = state.q;
    document.querySelectorAll("[data-filter]").forEach((b) => {
      b.setAttribute("aria-pressed", String(b.dataset.filter === state.filter));
    });
    setTab(tabId);
    if (h.cell && h.cell.includes(":")) {
      const [a, b] = h.cell.split(":", 2);
      if (Object.hasOwn(TABS[tabId].cells, `${a}:${b}`)) {
        selectCell(tabId, a, b);
        return;
      }
    } else if (h.cls && Object.hasOwn(TABS[tabId].classes, h.cls)) {
      selectClass(tabId, h.cls, true);
      return;
    }
    // Clear any previously open drawer/selection when the hash omits `cell` and `cls`.
    state.cell = "";
    state.cls = "";
    if (drawer) drawer.hidden = true;
    document.querySelectorAll(".cell-selected").forEach((el) => el.classList.remove("cell-selected"));
    Object.keys(TABS).forEach(clearCone);
  }

  window.addEventListener("hashchange", applyHash);
  applyHash();
})();
