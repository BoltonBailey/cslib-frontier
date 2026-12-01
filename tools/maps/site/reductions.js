// Problem Reduction Pathfinder & `enc_structure` Encoding Inspector (`maps/reductions.html`).
"use strict";

(() => {
  M.header("Reductions");
  const { problems, edges, encodings, stats } = M.data;
  const probById = Object.fromEntries(problems.map((p) => [p.id, p]));
  const encByName = Object.fromEntries(encodings.map((e) => [e.name, e]));

  M.tiles(document.getElementById("tiles"), [
    ["Problems", stats.problems, `${stats.completeProblems} with completeness/hardness`],
    ["Proved reductions", stats.edges, `${stats.explicitEdges} standalone theorems`],
    ["enc_structure records", stats.encodings, "Field-tuple encodings"],
    ["In the Guide", stats.guideCovered, "Linked tutorial chapters"],
  ]);

  // Index incoming and outgoing reductions per problem.
  const outEdges = {}, inEdges = {};
  problems.forEach((p) => { outEdges[p.id] = []; inEdges[p.id] = []; });
  edges.forEach((e) => {
    (outEdges[e.from] || (outEdges[e.from] = [])).push(e);
    (inEdges[e.to] || (inEdges[e.to] = [])).push(e);
  });

  const CLASS_COLORS = {
    "NP-complete": "var(--s2)",
    "NP-hard": "var(--s4)",
    "coNP-complete": "var(--s5)",
    "PSPACE-complete": "var(--s8)",
    "NL-complete": "var(--s3)",
    "SL-complete": "var(--s3)",
    "P-complete": "var(--s1)",
    "#P-complete": "var(--s7)",
    "Levin-hard": "var(--s6)",
  };
  function classColor(p) {
    const first = (p.classes && p.classes[0]) || "";
    for (const [k, c] of Object.entries(CLASS_COLORS)) {
      if (first.startsWith(k)) return c;
    }
    return "var(--other)";
  }

  const state = {
    mode: "problems",
    cls: "",
    q: "",
    prob: problems[0] ? problems[0].id : "",
    enc: encodings[0] ? encodings[0].name : "",
    from: probById.SAT ? "SAT" : (problems[0] ? problems[0].id : ""),
    to: probById.SubsetSum ? "SubsetSum" : (probById.Clique ? "Clique" : (problems[1] ? problems[1].id : "")),
    explicitOnly: false,
  };

  // ---- BFS Shortest-Path Finder -----------------------------------------------------------
  const fromSel = document.getElementById("from-prob");
  const toSel = document.getElementById("to-prob");
  const explicitChk = document.getElementById("explicit-only");
  const pathBox = document.getElementById("path-result");

  // Populate dropdowns with all problems involved in at least one edge (sorted alphabetically).
  const connectedIds = problems
    .filter((p) => (outEdges[p.id] && outEdges[p.id].length) || (inEdges[p.id] && inEdges[p.id].length))
    .map((p) => p.id)
    .sort((a, b) => a.localeCompare(b));
  const optsHtml = connectedIds.map((id) => `<option value="${M.esc(id)}">${M.esc(id)}</option>`).join("");
  fromSel.innerHTML = optsHtml;
  toSel.innerHTML = optsHtml;

  function findPath(src, dst, onlyExplicit) {
    if (!src || !dst) return null;
    if (src === dst) return [];
    const prev = Object.create(null);
    prev[src] = null;
    const queue = [src];
    while (queue.length) {
      const cur = queue.shift();
      for (const e of (outEdges[cur] || [])) {
        if (onlyExplicit && !e.explicit) continue;
        if (!(e.to in prev)) {
          prev[e.to] = e;
          if (e.to === dst) {
            const path = [];
            let at = dst;
            while (prev[at]) { path.push(prev[at]); at = prev[at].from; }
            return path.reverse();
          }
          queue.push(e.to);
        }
      }
    }
    return null;
  }

  let activePath = [];

  function updatePathfinder() {
    fromSel.value = state.from;
    toSel.value = state.to;
    explicitChk.checked = state.explicitOnly;
    if (!connectedIds.length) {
      pathBox.innerHTML = `<p class="empty">No reduction edges indexed.</p>`;
      activePath = [];
      return;
    }
    const path = findPath(state.from, state.to, state.explicitOnly);
    activePath = path || [];
    if (path === null) {
      // List reachable targets from `state.from` to guide the user!
      const reach = [];
      const seen = new Set([state.from]);
      const q = [state.from];
      while (q.length) {
        const c = q.shift();
        for (const e of (outEdges[c] || [])) {
          if (state.explicitOnly && !e.explicit) continue;
          if (!seen.has(e.to)) { seen.add(e.to); reach.push(e.to); q.push(e.to); }
        }
      }
      pathBox.innerHTML = `<p class="small">No directed reduction chain recorded from ` +
        `<code>${M.esc(state.from)}</code> to <code>${M.esc(state.to)}</code>` +
        `${state.explicitOnly ? " using standalone reduction theorems only" : ""}.</p>` +
        (reach.length
          ? `<p class="small">Reachable from <code>${M.esc(state.from)}</code> (${reach.length}): ` +
            reach.slice(0, 18).map((r) =>
              `<a href="#" data-set-to="${M.esc(r)}"><code>${M.esc(r)}</code></a>`
            ).join(", ") + (reach.length > 18 ? "…" : "") + `</p>`
          : `<p class="small muted">Note: many completeness theorems reduce directly from an arbitrary class language <code>A ∈ C</code> (via Cook–Levin) or chain through helper reductions; click a problem below to inspect its completeness theorem.</p>`);
      pathBox.querySelectorAll("[data-set-to]").forEach((a) => {
        a.onclick = (ev) => {
          ev.preventDefault();
          state.to = a.dataset.setTo;
          updatePathfinder();
          syncPathGraph();
          syncHash();
        };
      });
      return;
    }
    if (path.length === 0) {
      pathBox.innerHTML = `<p class="small">Source and target are both <code>${M.esc(state.from)}</code> (0 steps, reflexive).</p>`;
      return;
    }
    const chainSummary = [state.from, ...path.map((e) => e.to)]
      .map((id) => `<a href="#" data-pick-prob="${M.esc(id)}"><strong>${M.esc(id)}</strong></a>`)
      .join(" → ");
    const stepsHtml = path.map((e) => {
      const api = e.apiHref ? `<a href="${M.esc(e.apiHref)}">API</a>` : "";
      const src = `<a href="${M.esc(M.source(e.module, e.line))}">source:${e.line}</a>`;
      const encInfo = (e.encFrom || e.encTo)
        ? ` <span class="muted">[<code>${M.esc(e.encFrom || "?")}</code> → <code>${M.esc(e.encTo || "?")}</code>]</span>`
        : "";
      const guide = probById[e.to] && probById[e.to].guide
        ? ` · <a href="${M.esc(probById[e.to].guide.href)}">Guide</a>` : "";
      return `<li><strong>${M.esc(e.from)} → ${M.esc(e.to)}</strong> ` +
        `${M.pill(e.kind, e.explicit ? "good" : "")}${encInfo}<br>` +
        `<code>${M.esc(e.decl)}</code> · ${api}${api ? " · " : ""}${src}${guide}</li>`;
    }).join("");
    pathBox.innerHTML = `<div class="small">Shortest proved chain (${path.length} step${path.length === 1 ? "" : "s"}): ${chainSummary}</div>` +
      `<ol class="step-list">${stepsHtml}</ol>`;
    pathBox.querySelectorAll("[data-pick-prob]").forEach((a) => {
      a.onclick = (ev) => { ev.preventDefault(); pickProblem(a.dataset.pickProb); };
    });
  }

  fromSel.onchange = () => { state.from = fromSel.value; updatePathfinder(); syncPathGraph(); syncHash(); };
  toSel.onchange = () => { state.to = toSel.value; updatePathfinder(); syncPathGraph(); syncHash(); };
  explicitChk.onchange = () => { state.explicitOnly = explicitChk.checked; updatePathfinder(); renderGraph(); syncHash(); };
  document.getElementById("swap-btn").onclick = () => {
    [state.from, state.to] = [state.to, state.from];
    updatePathfinder();
    syncPathGraph();
    syncHash();
  };

  // ---- Class filter chips -----------------------------------------------------------------
  const classBuckets = [
    ["", "All"],
    ["NP-complete", "NP-complete"],
    ["NP-hard", "NP-hard"],
    ["coNP", "coNP"],
    ["NL-complete", "NL-complete"],
    ["P-complete", "P-complete"],
    ["PSPACE", "PSPACE"],
    ["#P", "#P counting"],
    ["Levin-hard", "Levin-hard (FNP)"],
  ];
  const chipHost = document.getElementById("cls-chips");
  chipHost.innerHTML = classBuckets.map(([val, label]) =>
    `<button type="button" class="chip" data-cls="${M.esc(val)}" aria-pressed="${val === state.cls}">${M.esc(label)}</button>`
  ).join("");
  chipHost.querySelectorAll("button").forEach((b) => {
    b.onclick = () => {
      state.cls = b.dataset.cls;
      chipHost.querySelectorAll("button").forEach((x) => x.setAttribute("aria-pressed", String(x === b)));
      renderGraph();
      renderList();
      syncHash();
    };
  });

  // ---- Layered SVG Reduction Graph --------------------------------------------------------
  const graphEl = document.getElementById("red-graph");
  const graphNoteEl = document.getElementById("red-graph-note");
  let renderedNodes = new Set();

  function matchesClass(p) {
    if (!state.cls) return true;
    return p.classes.some((c) => c.startsWith(state.cls));
  }

  function matchesProblemQuery(p, q) {
    if (!q) return true;
    return p.id.toLowerCase().includes(q) || p.title.toLowerCase().includes(q) ||
      p.encoding.toLowerCase().includes(q) || p.classes.join(" ").toLowerCase().includes(q) ||
      p.module.toLowerCase().includes(q);
  }

  function syncClassChips() {
    chipHost.querySelectorAll("button").forEach((x) => {
      x.setAttribute("aria-pressed", String(x.dataset.cls === state.cls));
    });
  }

  function syncPathGraph() {
    const needRerender = activePath.some((e) => !renderedNodes.has(e.from) || !renderedNodes.has(e.to));
    if (needRerender) renderGraph();
    else highlightGraph();
  }

  function renderGraph() {
    const activeEdges = edges.filter((e) => {
      if (state.explicitOnly && !e.explicit) return false;
      const pa = probById[e.from], pb = probById[e.to];
      if (!pa || !pb) return false;
      return !state.cls || matchesClass(pa) || matchesClass(pb);
    });
    // Deduplicate parallel edges between same `(from, to)` for crisp rendering.
    const uniqueEdges = [];
    const seenPair = new Set();
    activeEdges.forEach((e) => {
      const k = `${e.from}->${e.to}`;
      if (!seenPair.has(k)) { seenPair.add(k); uniqueEdges.push(e); }
    });

    const nodeIds = [];
    const seenNode = new Set();
    uniqueEdges.forEach((e) => {
      if (!seenNode.has(e.from)) { seenNode.add(e.from); nodeIds.push(e.from); }
      if (!seenNode.has(e.to)) { seenNode.add(e.to); nodeIds.push(e.to); }
    });
    if (!nodeIds.length) {
      renderedNodes = new Set();
      if (graphNoteEl) graphNoteEl.hidden = true;
      graphEl.innerHTML = `<p class="empty">No reduction edges match this filter (inspect complete problems in the table below).</p>`;
      return;
    }

    // Cap graph at top 60 most-connected nodes (plus any active path inside this filter) so labels stay crisp.
    const deg = {};
    uniqueEdges.forEach((e) => { deg[e.from] = (deg[e.from] || 0) + 1; deg[e.to] = (deg[e.to] || 0) + 1; });
    const keepSet = new Set(
      nodeIds.sort((a, b) => (deg[b] || 0) - (deg[a] || 0) || a.localeCompare(b)).slice(0, 60)
    );
    activePath.forEach((e) => {
      if (seenNode.has(e.from) && seenNode.has(e.to)) {
        keepSet.add(e.from);
        keepSet.add(e.to);
      }
    });
    const gEdges = uniqueEdges.filter((e) => keepSet.has(e.from) && keepSet.has(e.to));
    const gNodes = [...keepSet];
    renderedNodes = new Set(gNodes);
    if (graphNoteEl) {
      if (gNodes.length < nodeIds.length) {
        graphNoteEl.textContent = `Showing ${M.int(gNodes.length)} of ${M.int(nodeIds.length)} connected problems (top 60 by degree plus active path). Use class filters, the pathfinder, or the table below to inspect all problems.`;
        graphNoteEl.hidden = false;
      } else {
        graphNoteEl.hidden = true;
      }
    }

    // Greedy cycle-aware BFS depth assignment from roots (`SAT`, `STCON`, zero in-degree).
    const inDeg = Object.fromEntries(gNodes.map((n) => [n, 0]));
    const adj = Object.fromEntries(gNodes.map((n) => [n, []]));
    gEdges.forEach((e) => { inDeg[e.to]++; adj[e.from].push(e.to); });
    const layer = {};
    const roots = gNodes.filter((n) => inDeg[n] === 0 || n === "SAT" || n === "STCON");
    const q = roots.length ? [...roots] : [gNodes[0]];
    q.forEach((r) => { layer[r] = 0; });
    while (q.length) {
      const u = q.shift();
      for (const v of adj[u]) {
        if (!(v in layer)) {
          layer[v] = Math.min(6, layer[u] + 1);
          q.push(v);
        }
      }
    }
    gNodes.forEach((n) => { if (!(n in layer)) layer[n] = 0; });

    // Split overly wide layers into rows of at most 7 nodes so slot width (156px) stays well above max rect width (134px).
    const buckets = [];
    const maxL = Math.max(0, ...Object.values(layer));
    for (let l = 0; l <= maxL; l++) {
      const row = gNodes.filter((n) => layer[n] === l).sort((a, b) => (deg[b] || 0) - (deg[a] || 0) || a.localeCompare(b));
      for (let i = 0; i < row.length; i += 7) buckets.push(row.slice(i, i + 7));
    }

    const W = 1140;
    const padX = 24;
    const rowH = 56;
    const topY = 46;
    const H = Math.max(170, buckets.length * rowH + topY + 12);
    const coords = {};
    buckets.forEach((row, r) => {
      const y = topY + r * rowH;
      row.forEach((id, i) => {
        const x = padX + ((i + 0.5) / row.length) * (W - padX * 2);
        const w = Math.min(134, Math.max(58, id.length * 6.8 + 18));
        coords[id] = { x, y, w, h: 24 };
      });
    });

    let svg = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Problem reduction graph">`;
    svg += `<defs>
      <marker id="red-arr" viewBox="0 0 10 8" refX="9" refY="4" markerWidth="6" markerHeight="5" orient="auto">
        <path d="M0,0 L10,4 L0,8 z" fill="var(--axis)"/></marker>
      <marker id="red-hi" viewBox="0 0 10 8" refX="9" refY="4" markerWidth="6" markerHeight="5" orient="auto">
        <path d="M0,0 L10,4 L0,8 z" fill="var(--s2)"/></marker>
    </defs>`;

    gEdges.forEach((e) => {
      const a = coords[e.from], b = coords[e.to];
      if (!a || !b) return;
      const down = b.y >= a.y;
      const y1 = a.y + (down ? a.h / 2 : -a.h / 2);
      const y2 = b.y + (down ? -b.h / 2 : b.h / 2);
      const midY = (y1 + y2) / 2;
      let d;
      if (a.y === b.y) {
        // Offset left-to-right above and right-to-left below so reciprocal same-row edges stay distinct inside the viewBox.
        const goRight = b.x >= a.x;
        const ey = a.y + (goRight ? -a.h / 2 : a.h / 2);
        const cy = a.y + (goRight ? -34 : 34);
        d = `M${a.x.toFixed(1)},${ey.toFixed(1)} Q${((a.x + b.x) / 2).toFixed(1)},${cy.toFixed(1)} ${b.x.toFixed(1)},${ey.toFixed(1)}`;
      } else {
        d = `M${a.x.toFixed(1)},${y1.toFixed(1)} C${a.x.toFixed(1)},${midY.toFixed(1)} ${b.x.toFixed(1)},${midY.toFixed(1)} ${b.x.toFixed(1)},${y2.toFixed(1)}`;
      }
      const dash = e.explicit ? "" : ' stroke-dasharray="4,3"';
      svg += `<path class="g-edge" data-from="${M.esc(e.from)}" data-to="${M.esc(e.to)}" d="${d}" ` +
        `fill="none" stroke="var(--axis)" stroke-width="1.35"${dash} marker-end="url(#red-arr)" ` +
        `data-tip="${M.esc(`${e.from} → ${e.to} · ${e.kind} (${e.short})`)}"/>`;
    });

    gNodes.forEach((id) => {
      const p = probById[id];
      const c = coords[id];
      const col = classColor(p);
      const shortLbl = id.length > 18 ? id.slice(0, 17) + "…" : id;
      const tip = `${id}${p.classes.length ? " (" + p.classes.join(", ") + ")" : ""}${p.encoding ? " · enc: " + p.encoding : ""}`;
      svg += `<g class="g-node" tabindex="0" role="button" data-id="${M.esc(id)}" data-tip="${M.esc(tip)}">` +
        `<rect x="${(c.x - c.w / 2).toFixed(1)}" y="${(c.y - c.h / 2).toFixed(1)}" width="${c.w.toFixed(1)}" height="${c.h}" ` +
        `rx="6" fill="var(--surface)" stroke="${col}" stroke-width="1.7"/>` +
        `<text x="${c.x.toFixed(1)}" y="${(c.y + 4).toFixed(1)}" text-anchor="middle" font-size="11.3" font-weight="600" fill="var(--ink)">${M.esc(shortLbl)}</text></g>`;
    });

    svg += "</svg>";
    graphEl.innerHTML = svg;

    const activateNode = (id, shiftKey) => {
      if (shiftKey && connectedIds.includes(id)) {
        state.to = id;
        updatePathfinder();
        syncPathGraph();
        syncHash();
      } else {
        pickProblem(id);
      }
    };
    graphEl.querySelectorAll(".g-node").forEach((g) => {
      const id = g.dataset.id;
      g.onclick = (ev) => activateNode(id, ev.shiftKey);
      g.onkeydown = (ev) => {
        if (ev.key === "Enter" || ev.key === " ") {
          ev.preventDefault();
          activateNode(id, ev.shiftKey);
        }
      };
    });
    graphEl.querySelectorAll(".g-edge").forEach((el) => {
      el.onclick = () => {
        state.from = el.dataset.from;
        state.to = el.dataset.to;
        updatePathfinder();
        pickProblem(el.dataset.to);
      };
    });
    highlightGraph();
  }

  function highlightGraph() {
    const svg = graphEl.querySelector("svg");
    if (!svg) return;
    const pathPairs = new Set(activePath.map((e) => `${e.from}->${e.to}`));
    const pathNodes = new Set(activePath.flatMap((e) => [e.from, e.to]));
    svg.querySelectorAll(".g-edge").forEach((el) => {
      const onPath = pathPairs.has(`${el.dataset.from}->${el.dataset.to}`);
      el.setAttribute("stroke", onPath ? "var(--s2)" : "var(--axis)");
      el.setAttribute("stroke-width", onPath ? "2.5" : "1.35");
      el.setAttribute("marker-end", onPath ? "url(#red-hi)" : "url(#red-arr)");
    });
    svg.querySelectorAll(".g-node").forEach((g) => {
      g.classList.toggle("sel", g.dataset.id === state.prob || pathNodes.has(g.dataset.id));
    });
  }

  // ---- Inspector list & detail (Problems OR `enc_structure` records) ----------------------
  const listEl = document.getElementById("list");
  const detailEl = document.getElementById("detail");
  const countEl = document.getElementById("count");
  const qInput = document.getElementById("q");

  function renderEncTape(enc) {
    return `<div class="enc-tape">` + enc.fields.map((f, i) =>
      `<div class="enc-field ${f.framed ? "framed" : "tail"}">` +
      `<div class="fn">${i + 1}. ${M.esc(f.name)} ${f.framed ? M.pill("framed") : M.pill("tail")}</div>` +
      `<div class="fe"><code>${M.esc(f.enc)}</code></div>` +
      (f.type ? `<div class="ft">: <code>${M.esc(f.type)}</code></div>` : "") +
      (f.doc ? `<div class="ft">${M.esc(f.doc)}</div>` : "") +
      `</div>`
    ).join("") + `</div>`;
  }

  function renderProblemDetail(p) {
    if (!p) { detailEl.innerHTML = `<p class="empty">Select a problem to inspect.</p>`; return; }
    const outs = outEdges[p.id] || [];
    const ins = inEdges[p.id] || [];
    const encRec = p.encStruct ? encByName[p.encStruct] : null;
    let html = `<h3>${M.esc(p.id)}</h3>`;
    if (p.title && p.title !== p.id) html += `<div class="small muted">${M.esc(p.title)}</div>`;
    if (p.classes.length) {
      html += `<div class="chips" style="margin:8px 0">${p.classes.map((c) => M.pill(c, "accent", classColor(p))).join("")}</div>`;
    }
    html += `<div class="links">` +
      `<a href="${M.esc(p.apiHref)}">API module</a>` +
      `<a href="${M.esc(M.source(p.module))}"><code>${M.esc(p.module.replace("CslibFrontier/", ""))}</code></a>` +
      (p.guide ? `<a href="${M.esc(p.guide.href)}">Guide: ${M.esc(p.guide.title)}</a>` : "") +
      (connectedIds.includes(p.id) ? `<a href="#" id="set-from-btn">Use as From</a><a href="#" id="set-to-btn">Use as To</a>` : "") +
      `</div>`;
    if (p.summary) html += `<p class="small">${M.esc(p.summary)}</p>`;

    if (p.encoding) {
      html += `<div class="section-title">Instance encoding</div>` +
        `<p class="small"><code>${M.esc(p.encoding)}</code>` +
        (encRec ? ` — <code>enc_structure</code> for <code>${M.esc(encRec.struct)}</code> (<a href="${M.esc(M.source(encRec.module, encRec.line))}">source:${encRec.line}</a>)` : "") +
        `</p>`;
      if (encRec) {
        if (encRec.doc) html += `<p class="small muted">${M.esc(encRec.doc)}</p>`;
        html += renderEncTape(encRec);
      }
    }

    if (p.completeness.length) {
      html += `<div class="section-title">Completeness &amp; hardness theorems (${p.completeness.length})</div><ul class="step-list">`;
      p.completeness.forEach((c) => {
        html += `<li>${M.pill(c.kind)} <a href="${M.esc(c.apiHref)}"><code>${M.esc(c.decl)}</code></a> ` +
          `· <a href="${M.esc(M.source(c.module, c.line))}">L${c.line}</a>` +
          (c.encoding ? ` <span class="muted">(on <code>${M.esc(c.encoding)}</code>)</span>` : "") + `</li>`;
      });
      html += `</ul>`;
    }

    if (ins.length) {
      html += `<div class="section-title">Reductions into ${M.esc(p.id)} (${ins.length})</div><ul class="step-list">`;
      ins.forEach((e) => {
        html += `<li><a href="#" data-jump="${M.esc(e.from)}"><strong>${M.esc(e.from)}</strong></a> → ${M.esc(p.id)} ` +
          `${M.pill(e.kind)} · <a href="${M.esc(e.apiHref)}"><code>${M.esc(e.short)}</code></a> ` +
          `(<a href="${M.esc(M.source(e.module, e.line))}">L${e.line}</a>)</li>`;
      });
      html += `</ul>`;
    }

    if (outs.length) {
      html += `<div class="section-title">Reductions from ${M.esc(p.id)} (${outs.length})</div><ul class="step-list">`;
      outs.forEach((e) => {
        html += `<li>${M.esc(p.id)} → <a href="#" data-jump="${M.esc(e.to)}"><strong>${M.esc(e.to)}</strong></a> ` +
          `${M.pill(e.kind)} · <a href="${M.esc(e.apiHref)}"><code>${M.esc(e.short)}</code></a> ` +
          `(<a href="${M.esc(M.source(e.module, e.line))}">L${e.line}</a>)</li>`;
      });
      html += `</ul>`;
    }

    detailEl.innerHTML = html;
    detailEl.querySelectorAll("[data-jump]").forEach((a) => {
      a.onclick = (ev) => { ev.preventDefault(); pickProblem(a.dataset.jump); };
    });
    const fb = detailEl.querySelector("#set-from-btn");
    if (fb) fb.onclick = (ev) => { ev.preventDefault(); state.from = p.id; updatePathfinder(); syncPathGraph(); syncHash(); };
    const tb = detailEl.querySelector("#set-to-btn");
    if (tb) tb.onclick = (ev) => { ev.preventDefault(); state.to = p.id; updatePathfinder(); syncPathGraph(); syncHash(); };
  }

  function renderEncDetail(enc) {
    if (!enc) { detailEl.innerHTML = `<p class="empty">Select an encoding record to inspect.</p>`; return; }
    const users = problems.filter((p) =>
      p.encStruct === enc.name ||
      (p.encoding && p.encoding.split(/[\s()]+/).includes(enc.name))
    );
    let html = `<h3><code>${M.esc(enc.name)}</code></h3>` +
      `<div class="small">Record type: <code>${M.esc(enc.struct)}</code>${enc.params ? ` · params: <code>${M.esc(enc.params)}</code>` : ""}</div>` +
      `<div class="links"><a href="${M.esc(enc.apiHref)}">API declaration</a>` +
      `<a href="${M.esc(M.source(enc.module, enc.line))}"><code>${M.esc(enc.module.replace("CslibFrontier/", ""))}#L${enc.line}</code></a></div>`;
    if (enc.doc) html += `<p class="small">${M.esc(enc.doc)}</p>`;
    html += `<div class="section-title">Wire layout (${enc.fields.length} field${enc.fields.length === 1 ? "" : "s"}, right-nested <code>encPair</code>)</div>`;
    html += `<p class="small muted"><code>enc_structure</code> self-delimits (frames) every field before the last and emits the final field unframed, generating <code>_apply</code> and polynomial-time / logspace certificates automatically.</p>`;
    html += renderEncTape(enc);
    if (users.length) {
      html += `<div class="section-title">Used by problems (${users.length})</div><div class="chips">` +
        users.map((p) => `<button type="button" class="chip" data-prob="${M.esc(p.id)}">${M.esc(p.id)}</button>`).join("") +
        `</div>`;
    }
    detailEl.innerHTML = html;
    detailEl.querySelectorAll("[data-prob]").forEach((b) => {
      b.onclick = () => { state.mode = "problems"; syncModeButtons(); pickProblem(b.dataset.prob); };
    });
  }

  function renderList() {
    const q = state.q.trim().toLowerCase();
    if (state.mode === "problems") {
      const rows = problems.filter((p) => matchesClass(p) && matchesProblemQuery(p, q));
      countEl.textContent = `${M.int(rows.length)} of ${M.int(problems.length)} problems`;
      if (rows.length && !rows.some((r) => r.id === state.prob)) state.prob = rows[0].id;
      listEl.innerHTML = `<table><thead><tr><th>Problem</th><th>Class</th><th>Encoding</th><th class="r">In/Out</th></tr></thead><tbody>` +
        rows.map((p) => {
          const degStr = `${(inEdges[p.id] || []).length}/${(outEdges[p.id] || []).length}`;
          return `<tr data-id="${M.esc(p.id)}" aria-selected="${p.id === state.prob}">` +
            `<td class="name"><strong>${M.esc(p.id)}</strong>${p.guide ? ' <span class="muted" title="Covered in Guide">📖</span>' : ""}</td>` +
            `<td>${p.classes.slice(0, 2).map((c) => M.pill(c)).join(" ")}</td>` +
            `<td class="name"><code>${M.esc(p.encoding || "—")}</code></td>` +
            `<td class="r">${degStr}</td></tr>`;
        }).join("") + `</tbody></table>`;
      listEl.querySelectorAll("tbody tr").forEach((tr) => {
        tr.onclick = () => pickProblem(tr.dataset.id);
      });
      renderProblemDetail(rows.find((r) => r.id === state.prob) || rows[0]);
    } else {
      const rows = encodings.filter((e) => {
        if (!q) return true;
        return e.name.toLowerCase().includes(q) || e.struct.toLowerCase().includes(q) ||
          e.doc.toLowerCase().includes(q) || e.fields.some((f) => f.name.toLowerCase().includes(q) || f.enc.toLowerCase().includes(q));
      });
      countEl.textContent = `${M.int(rows.length)} of ${M.int(encodings.length)} enc_structure definitions`;
      if (rows.length && !rows.some((r) => r.name === state.enc)) state.enc = rows[0].name;
      listEl.innerHTML = `<table><thead><tr><th>Encoding</th><th>Structure</th><th class="r">Fields</th></tr></thead><tbody>` +
        rows.map((e) =>
          `<tr data-enc="${M.esc(e.name)}" aria-selected="${e.name === state.enc}">` +
          `<td class="name"><code>${M.esc(e.name)}</code></td>` +
          `<td class="name"><code>${M.esc(e.struct)}</code></td>` +
          `<td class="r">${e.fields.length}</td></tr>`
        ).join("") + `</tbody></table>`;
      listEl.querySelectorAll("tbody tr").forEach((tr) => {
        tr.onclick = () => { state.enc = tr.dataset.enc; renderList(); syncHash(); };
      });
      renderEncDetail(rows.find((r) => r.name === state.enc) || rows[0]);
    }
  }

  function pickProblem(id) {
    if (!M.has(probById, id)) return;
    const p = probById[id];
    let graphDirty = false;
    if (state.cls && !matchesClass(p)) {
      state.cls = "";
      syncClassChips();
      graphDirty = true;
    }
    if (state.q && !matchesProblemQuery(p, state.q.trim().toLowerCase())) {
      state.q = "";
      qInput.value = "";
    }
    state.prob = id;
    if (state.mode !== "problems") { state.mode = "problems"; syncModeButtons(); }
    renderList();
    if (graphDirty) renderGraph();
    else syncPathGraph();
    syncHash();
  }

  function syncModeButtons() {
    document.querySelectorAll("#view-mode button").forEach((b) => {
      b.setAttribute("aria-pressed", String(b.dataset.mode === state.mode));
    });
  }

  document.querySelectorAll("#view-mode button").forEach((b) => {
    b.onclick = () => { state.mode = b.dataset.mode; syncModeButtons(); renderList(); syncHash(); };
  });
  qInput.oninput = () => { state.q = qInput.value; renderList(); syncHash(); };

  function syncHash() {
    M.setHash({
      mode: state.mode !== "problems" ? state.mode : "",
      prob: state.mode === "problems" ? state.prob : "",
      enc: state.mode === "encodings" ? state.enc : "",
      from: state.from,
      to: state.to,
      cls: state.cls,
      q: state.q,
    });
  }

  const validClasses = new Set(classBuckets.map(([val]) => val));
  const defaultFrom = state.from;
  const defaultTo = state.to;
  function applyHash() {
    const h = M.getHash();
    state.mode = h.mode === "encodings" ? "encodings" : "problems";
    state.prob = (h.prob && M.has(probById, h.prob)) ? h.prob : (problems[0] ? problems[0].id : "");
    state.enc = (h.enc && M.has(encByName, h.enc)) ? h.enc : (encodings[0] ? encodings[0].name : "");
    state.from = (h.from && connectedIds.includes(h.from)) ? h.from : defaultFrom;
    state.to = (h.to && connectedIds.includes(h.to)) ? h.to : defaultTo;
    state.cls = (h.cls && validClasses.has(h.cls)) ? h.cls : "";
    state.q = h.q || "";
    qInput.value = state.q;
    syncModeButtons();
    syncClassChips();
    updatePathfinder();
    renderGraph();
    renderList();
  }

  applyHash();
  window.addEventListener("hashchange", applyHash);
})();
