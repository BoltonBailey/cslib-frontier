// Live Computation-Model Map & Simulation Bridge Network (`maps/models.html`).
"use strict";

(() => {
  M.header("Models");
  const { models, bridges, frozenManual, stats } = M.data;
  const byId = Object.fromEntries(models.map((m) => [m.id, m]));

  const families = [...new Set(models.map((m) => m.family))];
  const famColor = Object.fromEntries(families.map((f, i) => [f, M.colorAt(i)]));

  M.tiles(document.getElementById("tiles"), [
    ["Computation-model families", stats.models, "Live source counts"],
    ["Verified bridge theorems", stats.bridges, `${stats.bidirectional} bidirectional equivalences`],
    ["Modules in model subtrees", stats.modulesCovered, "Rebuilt from checkout"],
    ["Public theorems", stats.theoremsCovered, "Across model subtrees"],
    ["Frozen Nov 2026 map", stats.frozenEntries, "Reference entries in manual/"],
  ]);

  // Fixed clean editorial layout coordinates `(x, y)` on a 1120 × 444 canvas, centered around
  // `multitape-tm` so every simulation and characterization theorem reads at a glance.
  const LAYOUT = {
    "singletape-tm":     [140, 78],
    "oracle-tm":         [420, 58],
    "descriptive-fo":    [720, 58],
    "sql":               [985, 74],
    "multitape-tm":      [430, 194],
    "word-ram":          [145, 224],
    "probcomp":          [735, 182],
    "quantum":           [985, 194],
    "query-cellprobe":   [145, 356],
    "communication":     [405, 356],
    "boolean-circuit":   [700, 320],
    "branching-program": [980, 310],
    "arithmetic-circuit":[865, 404],
  };

  // Explicit quadratic control points for long bridges that would otherwise cross behind intermediate nodes.
  const CURVE_CTRL = {
    "quantum->multitape-tm": [730, 96],
    "arithmetic-circuit->multitape-tm": [555, 396],
  };

  const state = { id: "multitape-tm", family: "", q: "" };
  const graphEl = document.getElementById("model-graph");

  function rectEdgePoint(center, toward, halfW, halfH, pad) {
    const dx = toward[0] - center[0];
    const dy = toward[1] - center[1];
    const len = Math.hypot(dx, dy) || 1;
    const ux = dx / len, uy = dy / len;
    const tx = Math.abs(ux) > 1e-6 ? (halfW + pad) / Math.abs(ux) : Infinity;
    const ty = Math.abs(uy) > 1e-6 ? (halfH + pad) / Math.abs(uy) : Infinity;
    const t = Math.min(tx, ty);
    return [center[0] + ux * t, center[1] + uy * t];
  }

  function renderGraph() {
    const W = 1120, H = 444;
    const nw = 200, nh = 44;
    const halfW = nw / 2, halfH = nh / 2;
    let svg = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Computation models and proved simulation bridge theorems">`;
    svg += `<defs>
      <marker id="m-arr" viewBox="0 0 10 8" refX="9" refY="4" markerWidth="6.5" markerHeight="5.5" orient="auto">
        <path d="M0,0 L10,4 L0,8 z" fill="var(--axis)"/></marker>
      <marker id="m-eq" viewBox="0 0 10 8" refX="9" refY="4" markerWidth="6.5" markerHeight="5.5" orient="auto">
        <path d="M0,0 L10,4 L0,8 z" fill="var(--s3)"/></marker>
      <marker id="m-eq-rev" viewBox="0 0 10 8" refX="1" refY="4" markerWidth="6.5" markerHeight="5.5" orient="auto">
        <path d="M10,0 L0,4 L10,8 z" fill="var(--s3)"/></marker>
    </defs>`;

    // Count parallel bridges between same unordered pair to curve them apart cleanly.
    const pairTotal = {};
    bridges.forEach((b) => {
      const pk = [b.from, b.to].sort().join(":");
      pairTotal[pk] = (pairTotal[pk] || 0) + 1;
    });
    const pairSeen = {};
    bridges.forEach((b, idx) => {
      const p1 = LAYOUT[b.from], p2 = LAYOUT[b.to];
      if (!p1 || !p2) return;
      const pk = [b.from, b.to].sort().join(":");
      const k = pairSeen[pk] || 0;
      pairSeen[pk] = k + 1;
      const total = pairTotal[pk];
      const dx = p2[0] - p1[0], dy = p2[1] - p1[1];
      const len = Math.hypot(dx, dy) || 1;
      const ux = dx / len, uy = dy / len;
      const custom = CURVE_CTRL[`${b.from}->${b.to}`];
      let mx, my;
      if (custom) {
        [mx, my] = custom;
      } else {
        const off = total === 1 ? 0 : (k - (total - 1) / 2) * 34;
        mx = (p1[0] + p2[0]) / 2 - uy * off;
        my = (p1[1] + p2[1]) / 2 + ux * off;
      }
      // Aim each endpoint from the node center toward the curve control point so arrows sit outside the box.
      const [x1, y1] = rectEdgePoint(p1, [mx, my], halfW, halfH, 2.5);
      const [x2, y2] = rectEdgePoint(p2, [mx, my], halfW, halfH, 2.5);
      const col = b.bidirectional ? "var(--s3)" : "var(--axis)";
      const sw = b.bidirectional ? "2.1" : "1.6";
      const markers = b.bidirectional
        ? `marker-start="url(#m-eq-rev)" marker-end="url(#m-eq)"`
        : `marker-end="url(#m-arr)"`;
      svg += `<path class="g-edge" data-idx="${idx}" data-from="${M.esc(b.from)}" data-to="${M.esc(b.to)}" ` +
        `d="M${x1.toFixed(1)},${y1.toFixed(1)} Q${mx.toFixed(1)},${my.toFixed(1)} ${x2.toFixed(1)},${y2.toFixed(1)}" ` +
        `fill="none" stroke="${col}" stroke-width="${sw}" ${markers} ` +
        `data-tip="${M.esc(`${b.label} — ${b.short}`)}" />`;
    });

    models.forEach((m) => {
      const p = LAYOUT[m.id] || [560, 220];
      const col = famColor[m.family] || "var(--s1)";
      const shortName = m.name.length > 26 ? m.name.slice(0, 25) + "…" : m.name;
      svg += `<g class="g-node${m.id === state.id ? " sel" : ""}" tabindex="0" role="button" data-id="${M.esc(m.id)}" ` +
        `data-tip="${M.esc(`${m.name}: ${m.modules} modules, ${M.int(m.theorems)} theorems`)}">` +
        `<rect x="${(p[0] - halfW).toFixed(1)}" y="${(p[1] - halfH).toFixed(1)}" width="${nw}" height="${nh}" rx="8" ` +
        `fill="var(--surface)" stroke="${col}" stroke-width="1.8"/>` +
        `<text x="${p[0].toFixed(1)}" y="${(p[1] - 3).toFixed(1)}" text-anchor="middle" font-size="11.2" font-weight="650" fill="var(--ink)">${M.esc(shortName)}</text>` +
        `<text x="${p[0].toFixed(1)}" y="${(p[1] + 12.5).toFixed(1)}" text-anchor="middle" font-size="10.2" fill="var(--ink2)">${M.int(m.modules)} mods · ${M.int(m.theorems)} thms</text></g>`;
    });

    svg += "</svg>";
    graphEl.innerHTML = svg;

    const svgEl = graphEl.querySelector("svg");
    const selectModel = (id) => {
      if (!M.has(byId, id)) return;
      if (state.family && byId[id].family !== state.family) state.family = "";
      if (state.q) { state.q = ""; qInput.value = ""; }
      state.id = id;
      render();
      syncHash();
    };
    graphEl.querySelectorAll(".g-node").forEach((g) => {
      const id = g.dataset.id;
      g.onmouseenter = () => {
        svgEl.classList.add("svg-dim");
        const nbrs = new Set([id]);
        svgEl.querySelectorAll(".g-edge").forEach((e) => {
          const hit = e.dataset.from === id || e.dataset.to === id;
          e.classList.toggle("hi", hit);
          if (hit) { nbrs.add(e.dataset.from); nbrs.add(e.dataset.to); }
        });
        svgEl.querySelectorAll(".g-node").forEach((n) => n.classList.toggle("hi", nbrs.has(n.dataset.id)));
      };
      g.onmouseleave = () => {
        svgEl.classList.remove("svg-dim");
        svgEl.querySelectorAll(".hi").forEach((x) => x.classList.remove("hi"));
      };
      g.onclick = () => selectModel(id);
      g.onkeydown = (ev) => {
        if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); selectModel(id); }
      };
    });
    graphEl.querySelectorAll(".g-edge").forEach((e) => {
      e.onclick = () => selectModel(e.dataset.from);
    });
  }

  // Family chips.
  const famHost = document.getElementById("fam-chips");
  famHost.innerHTML =
    `<button type="button" class="chip" data-fam="" aria-pressed="true">All families</button>` +
    families.map((f) =>
      `<button type="button" class="chip" data-fam="${M.esc(f)}" aria-pressed="false">` +
      `<span class="key" style="background:${famColor[f]}"></span>${M.esc(f)}</button>`
    ).join("");

  const qInput = document.getElementById("q");
  const listEl = document.getElementById("list");
  const detailEl = document.getElementById("detail");

  function renderDetail(m) {
    if (!m) { detailEl.innerHTML = `<p class="empty">No matching computation model.</p>`; return; }
    const relBridges = bridges.filter((b) => b.from === m.id || b.to === m.id);
    let html = `<h3>${M.esc(m.name)}</h3>` +
      `<div class="chips" style="margin:6px 0">${M.pill(m.family, "accent", famColor[m.family])} ` +
      `${M.pill(`${M.int(m.modules)} modules`)} ${M.pill(`${M.int(m.theorems)} theorems`)} ${M.pill(`${M.int(m.defs)} defs`)}</div>` +
      `<div class="links">` +
      `<a href="${M.esc(m.apiHref)}">Primary API module</a>` +
      `<a href="${M.esc(M.source(m.primaryModule))}">Source</a>` +
      (m.guide ? `<a href="${M.esc(m.guide.href)}">Guide: ${M.esc(m.guide.title)}</a>` : "") +
      `<a href="${M.esc(M.source(frozenManual.path))}">Frozen Nov 2026 map</a></div>` +
      `<p class="small">${M.esc(m.summary)}</p>` +
      `<div class="section-title">Cost measure</div><p class="small">${M.esc(m.costModel)}</p>` +
      `<div class="section-title">Input &amp; data encoding</div><p class="small">${M.esc(m.encoding)}</p>` +
      `<div class="section-title">Captured classes &amp; landmarks</div><p class="small">${M.esc(m.classes)}</p>` +
      `<div class="section-title">Repository subtrees</div><div class="chips">` +
      m.paths.map((p) => `<a class="chip" href="${M.esc(M.tree(p))}"><code>${M.esc(p.replace("CslibFrontier/", ""))}</code></a>`).join("") +
      `</div>`;

    html += `<div class="section-title">Proved simulation &amp; equivalence bridges (${relBridges.length})</div>`;
    if (relBridges.length) {
      html += `<ul class="step-list">` + relBridges.map((b) => {
        const other = b.from === m.id ? b.to : b.from;
        const arrow = b.bidirectional ? "↔" : (b.from === m.id ? "→" : "←");
        const resBadge = b.result
          ? ` <a class="pill good" href="${M.esc(M.resultHref(b.result.id))}">registered result</a>` : "";
        return `<li><strong>${M.esc(b.label)}</strong> ` +
          `${b.bidirectional ? M.pill("equivalence", "good") : M.pill("simulation / transfer")}${resBadge} ` +
          `(${arrow} <a href="#" data-jump="${M.esc(other)}">${M.esc(byId[other].name)}</a>)<br>` +
          `<a href="${M.esc(b.apiHref)}"><code>${M.esc(b.decl)}</code></a> · ` +
          `<a href="${M.esc(M.source(b.module, b.line))}"><code>${M.esc(b.module.replace("CslibFrontier/", ""))}#L${b.line}</code></a>` +
          `<div class="small muted">${M.esc(b.note)}</div></li>`;
      }).join("") + `</ul>`;
    } else {
      html += `<p class="small muted">Standalone executable relational/query model (see Guide and primary API module for verified query rewrite equivalences).</p>`;
    }
    detailEl.innerHTML = html;
    detailEl.querySelectorAll("[data-jump]").forEach((a) => {
      a.onclick = (ev) => {
        ev.preventDefault();
        state.id = a.dataset.jump;
        state.family = "";
        state.q = "";
        qInput.value = "";
        render();
        syncHash();
      };
    });
  }

  function render() {
    famHost.querySelectorAll("button").forEach((b) => {
      b.setAttribute("aria-pressed", String(b.dataset.fam === state.family));
    });
    const q = state.q.trim().toLowerCase();
    const rows = models.filter((m) => {
      if (state.family && m.family !== state.family) return false;
      if (!q) return true;
      const bText = bridges.filter((b) => b.from === m.id || b.to === m.id)
        .map((b) => `${b.label} ${b.decl} ${b.note}`).join(" ").toLowerCase();
      return m.name.toLowerCase().includes(q) || m.costModel.toLowerCase().includes(q) ||
        m.encoding.toLowerCase().includes(q) || m.classes.toLowerCase().includes(q) ||
        m.summary.toLowerCase().includes(q) || bText.includes(q);
    });
    if (rows.length && !rows.some((r) => r.id === state.id)) state.id = rows[0].id;

    listEl.innerHTML = `<table><thead><tr><th>Computation model</th><th class="r">Mods</th><th class="r">Thms</th><th class="r">Bridges</th></tr></thead><tbody>` +
      rows.map((m) => {
        const bc = bridges.filter((b) => b.from === m.id || b.to === m.id).length;
        return `<tr data-id="${M.esc(m.id)}" aria-selected="${m.id === state.id}">` +
          `<td class="name"><strong>${M.esc(m.name)}</strong><div class="small muted">${M.esc(m.family)}</div></td>` +
          `<td class="r">${M.int(m.modules)}</td>` +
          `<td class="r">${M.int(m.theorems)}</td>` +
          `<td class="r">${bc}</td></tr>`;
      }).join("") + `</tbody></table>`;
    listEl.querySelectorAll("tbody tr").forEach((tr) => {
      tr.onclick = () => { state.id = tr.dataset.id; render(); syncHash(); };
    });
    graphEl.querySelectorAll(".g-node").forEach((g) => g.classList.toggle("sel", g.dataset.id === state.id));
    renderDetail(rows.find((r) => r.id === state.id) || rows[0]);
  }

  function syncHash() {
    M.setHash({ id: state.id, family: state.family, q: state.q });
  }

  famHost.querySelectorAll("button").forEach((b) => {
    b.onclick = () => { state.family = b.dataset.fam; render(); syncHash(); };
  });
  qInput.oninput = () => { state.q = qInput.value; render(); syncHash(); };

  function applyHash() {
    const h = M.getHash();
    state.family = (h.family && families.includes(h.family)) ? h.family : "";
    state.q = h.q || "";
    qInput.value = state.q;
    state.id = (h.id && M.has(byId, h.id)) ? h.id : (models[0] ? models[0].id : "multitape-tm");
  }

  applyHash();
  renderGraph();
  render();
  window.addEventListener("hashchange", () => { applyHash(); render(); });
})();
