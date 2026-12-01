// Cryptographic Assumptions & Security Atlas (`maps/crypto.html`).
"use strict";

(() => {
  M.header("Crypto");
  const { inventoryPath, assumptions, sections, theorems, flagships, baselines, stats } = M.data;
  const assumpById = Object.fromEntries(assumptions.map((a) => [a.id, a]));
  const flagById = Object.fromEntries(flagships.map((f) => [f.id, f]));

  M.tiles(document.getElementById("tiles"), [
    ["Registered assumptions", stats.assumptions, `Across ${stats.sections} inventory sections`],
    ["Standard / Novel / Vocab", `${stats.standard} / ${stats.novel} / ${stats.vocabulary}`,
     `${stats.locatorVerified} standard locators verified`],
    ["Non-vacuity tests", stats.withNonvacuity,
     `${stats.assumptions - stats.withNonvacuity} without listed test`],
    ["Security theorems linked", stats.securityTheorems,
     `${stats.flaggedTheorems} in advisory premise baseline`],
    ["Flagship constructions", stats.flagships, "Interactive trust bases"],
    ["Locator not verified", stats.locatorUnverified, "Tracked in CI baseline"],
  ]);

  const STATUS_PILL = {
    standard: (a) => a.locatorUnverified
      ? M.pill("standard (locator unverified)", "warn", "var(--warning)")
      : M.pill("standard · verified", "good", "var(--good)"),
    novel: () => M.pill("novel (library)", "warn", "var(--s2)"),
    vocabulary: () => M.pill("vocabulary", "", "var(--s7)"),
  };

  const state = {
    mode: "assumptions",
    q: "",
    section: "",
    status: "",
    id: assumptions[0] ? assumptions[0].id : "",
    flagId: flagships[0] ? flagships[0].id : "",
  };

  // Populate section selector.
  const secSel = document.getElementById("section-sel");
  secSel.innerHTML = `<option value="">All ${sections.length} sections</option>` +
    sections.map((s) =>
      `<option value="${M.esc(s.title)}">${M.esc(s.title)} (${s.count || s.proseItems.length})</option>`
    ).join("");
  const statusSel = document.getElementById("status-sel");
  const qInput = document.getElementById("q");
  const listEl = document.getElementById("list");
  const detailEl = document.getElementById("detail");
  const countEl = document.getElementById("count");
  const explorerEl = document.getElementById("explorer");
  const basePanel = document.getElementById("baseline-panel");

  // ---- Bipartite SVG Graph: Inventory Sections ↔ Flagship Constructions ------------------
  function renderBipartite() {
    const host = document.getElementById("crypto-graph");
    const leftSecs = sections.filter((s) => s.count > 0);
    const rightFlags = flagships.filter((f) => f.modules > 0);
    const secIdx = Object.fromEntries(leftSecs.map((s, i) => [s.title, i]));

    // Build weighted edges `(section, flagship) -> count of shared assumptions`.
    const links = [];
    rightFlags.forEach((f, ri) => {
      const bySec = {};
      f.assumptions.forEach((aid) => {
        const a = assumpById[aid];
        if (a && a.section in secIdx) bySec[a.section] = (bySec[a.section] || 0) + 1;
      });
      Object.entries(bySec).forEach(([sec, cnt]) => {
        links.push({ li: secIdx[sec], ri, sec, fid: f.id, fname: f.name, count: cnt });
      });
    });

    const rows = Math.max(leftSecs.length, rightFlags.length);
    const W = 1140, padY = 24, rowH = 32;
    const H = Math.max(220, rows * rowH + padY * 2);
    const lx = 290, rx = W - 290;
    const ly = (i) => padY + ((i + 0.5) / Math.max(1, leftSecs.length)) * (H - padY * 2);
    const ry = (i) => padY + ((i + 0.5) / Math.max(1, rightFlags.length)) * (H - padY * 2);

    let svg = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Bipartite graph connecting assumption sections to flagship constructions">`;
    links.forEach((lk) => {
      const y1 = ly(lk.li), y2 = ry(lk.ri);
      const col = M.colorAt(lk.li);
      const sw = Math.min(4.2, 0.9 + lk.count * 0.45).toFixed(1);
      const d = `M${lx + 6},${y1.toFixed(1)} C${(W * 0.46).toFixed(0)},${y1.toFixed(1)} ${(W * 0.54).toFixed(0)},${y2.toFixed(1)} ${rx - 6},${y2.toFixed(1)}`;
      svg += `<path class="g-edge" data-sec="${M.esc(lk.sec)}" data-fid="${M.esc(lk.fid)}" d="${d}" ` +
        `fill="none" stroke="${col}" stroke-opacity="0.34" stroke-width="${sw}" ` +
        `data-tip="${M.esc(`${lk.sec} → ${lk.fname}: ${lk.count} assumption${lk.count === 1 ? "" : "s"}`)}"/>`;
    });

    leftSecs.forEach((s, i) => {
      const y = ly(i), col = M.colorAt(i);
      const lbl = s.title.length > 38 ? s.title.slice(0, 37) + "…" : s.title;
      svg += `<g class="g-node" tabindex="0" role="button" data-sec="${M.esc(s.title)}" ` +
        `data-tip="${M.esc(`${s.title}: ${s.count} assumptions (click to filter)`)}">` +
        `<rect x="10" y="${(y - 12).toFixed(1)}" width="${lx - 10}" height="24" rx="6" fill="var(--surface)" stroke="${col}" stroke-width="1.5"/>` +
        `<text x="20" y="${(y + 4).toFixed(1)}" font-size="11.5" font-weight="600" fill="var(--ink)">${M.esc(lbl)}</text>` +
        `<text x="${lx - 8}" y="${(y + 4).toFixed(1)}" text-anchor="end" font-size="11" fill="var(--ink2)">${s.count}</text></g>`;
    });

    rightFlags.forEach((f, i) => {
      const y = ry(i);
      const lbl = f.name.length > 31 ? f.name.slice(0, 30) + "…" : f.name;
      svg += `<g class="g-node" tabindex="0" role="button" data-fid="${M.esc(f.id)}" ` +
        `data-tip="${M.esc(`${f.name}: ${f.assumptions.length} assumptions, ${f.theoremCount} security theorems, ${f.modules} modules`)}">` +
        `<rect x="${rx}" y="${(y - 12).toFixed(1)}" width="${W - rx - 10}" height="24" rx="6" fill="var(--surface)" stroke="var(--axis)" stroke-width="1.5"/>` +
        `<text x="${rx + 10}" y="${(y + 4).toFixed(1)}" font-size="11.5" font-weight="600" fill="var(--ink)">${M.esc(lbl)}</text>` +
        `<text x="${W - 18}" y="${(y + 4).toFixed(1)}" text-anchor="end" font-size="11" fill="var(--ink2)">${f.assumptions.length}A · ${f.theoremCount}T</text></g>`;
    });

    svg += "</svg>";
    host.innerHTML = svg;

    const svgEl = host.querySelector("svg");
    host.querySelectorAll(".g-node[data-sec]").forEach((g) => {
      const sec = g.dataset.sec;
      g.onmouseenter = () => highlightBip(svgEl, (e) => e.dataset.sec === sec);
      g.onmouseleave = () => clearBip(svgEl);
      g.onclick = () => {
        state.mode = "assumptions";
        state.section = state.section === sec ? "" : sec;
        secSel.value = state.section;
        render();
        syncHash();
      };
    });
    host.querySelectorAll(".g-node[data-fid]").forEach((g) => {
      const fid = g.dataset.fid;
      g.onmouseenter = () => highlightBip(svgEl, (e) => e.dataset.fid === fid);
      g.onmouseleave = () => clearBip(svgEl);
      g.onclick = () => {
        state.mode = "flagships";
        state.flagId = fid;
        render();
        syncHash();
      };
    });
  }

  function highlightBip(svg, pred) {
    const keepSec = new Set(), keepFid = new Set();
    svg.classList.add("svg-dim");
    svg.querySelectorAll(".g-edge").forEach((e) => {
      const on = pred(e);
      e.classList.toggle("hi", on);
      if (on) { keepSec.add(e.dataset.sec); keepFid.add(e.dataset.fid); e.setAttribute("stroke-opacity", "0.85"); }
    });
    svg.querySelectorAll(".g-node").forEach((n) => {
      n.classList.toggle("hi", (n.dataset.sec && keepSec.has(n.dataset.sec)) || (n.dataset.fid && keepFid.has(n.dataset.fid)) || pred(n));
    });
  }

  function clearBip(svg) {
    svg.classList.remove("svg-dim");
    svg.querySelectorAll(".hi").forEach((x) => x.classList.remove("hi"));
    svg.querySelectorAll(".g-edge").forEach((e) => e.setAttribute("stroke-opacity", "0.34"));
  }

  // ---- Detail renderers -------------------------------------------------------------------
  function renderTheoremRow(tid) {
    const t = theorems[tid];
    if (!t) return "";
    const badges = [];
    if (t.isStep) badges.push(M.pill("step / idealized", "warn"));
    if (t.premiseFlag) badges.push(M.pill("premise baseline", "warn"));
    if (t.reductionGap) badges.push(M.pill("reduction gap (#5293)", "crit"));
    if (t.certifiedReduction) badges.push(M.pill("certified reduction", "good"));
    if (t.result) badges.push(`<a class="pill good" href="${M.esc(M.resultHref(t.result.id))}">registered result</a>`);
    const api = t.apiHref ? `<a href="${M.esc(t.apiHref)}"><code>${M.esc(t.short)}</code></a>` : `<code>${M.esc(t.short)}</code>`;
    const note = t.premiseFlag ? `<div class="small muted">Baseline note (<code>${M.esc(t.premiseFlag.premises.join(", "))}</code>): ${M.esc(t.premiseFlag.why.slice(0, 220))}${t.premiseFlag.why.length > 220 ? "…" : ""}</div>` : "";
    return `<li>${api} · <a href="${M.esc(M.source(t.module, t.line))}">${M.esc(t.module.replace("CslibFrontier/Crypto/", ""))}#L${t.line}</a> ` +
      `${badges.join(" ")}${note}</li>`;
  }

  function renderAssumptionDetail(a) {
    if (!a) { detailEl.innerHTML = `<p class="empty">No matching assumption.</p>`; return; }
    const pillFn = STATUS_PILL[a.status] || (() => M.pill(a.status));
    let html = `<h3><code>${M.esc(a.id)}</code></h3>` +
      `<div class="chips" style="margin:6px 0">${pillFn(a)} ${M.pill(a.section)} ` +
      `${a.hasNonvacuity ? M.pill("non-vacuity tested", "good") : M.pill("no non-vacuity link")}</div>` +
      `<div class="links">` +
      (a.apiHref ? `<a href="${M.esc(a.apiHref)}">API declaration</a>` : "") +
      (a.module ? `<a href="${M.esc(M.source(a.module, a.defLine))}">Definition source</a>` : "") +
      `<a href="${M.esc(M.source(inventoryPath, a.line))}">assumptions.md#L${a.line}</a></div>`;

    if (a.status === "novel") {
      html += `<div class="callout">Novel to this library: supports theorems presented as original and named for this assumption; never presented as an unmodified cited result.</div>`;
    }
    if (a.source && a.source !== "—") {
      html += `<div class="section-title">Cited source &amp; locator</div><p class="small">${M.esc(a.source)}</p>`;
    }
    if (a.deviations && a.deviations !== "—") {
      html += `<div class="section-title">Formalization deviations &amp; relations</div><p class="small">${M.esc(a.deviations)}</p>`;
    }
    if (a.nonvacuity.length) {
      html += `<div class="section-title">Compiled non-vacuity tests</div><ul class="step-list">` +
        a.nonvacuity.map((nv) =>
          `<li><a href="${M.esc(M.source(nv.path))}"><code>${M.esc(nv.file)}</code></a>` +
          (nv.theorems.length ? ` — ${nv.theorems.map((t) => `<code>${M.esc(t)}</code>`).join(", ")}` : "") + `</li>`
        ).join("") + `</ul>`;
    }
    if (a.flagships.length) {
      html += `<div class="section-title">Flagship constructions touching this assumption</div><div class="chips">` +
        a.flagships.map((fid) =>
          `<button type="button" class="chip" data-fid="${M.esc(fid)}">${M.esc(flagById[fid].name)}</button>`
        ).join("") + `</div>`;
    }
    html += `<div class="section-title">Blast radius: public security theorems (${a.theorems.length})</div>`;
    if (a.theorems.length) {
      html += `<ul class="step-list">${a.theorems.slice(0, 40).map(renderTheoremRow).join("")}</ul>`;
      if (a.theorems.length > 40) {
        html += `<p class="small muted">Showing 40 of ${a.theorems.length} matching theorems.</p>`;
      }
    } else {
      html += `<p class="small muted">No matching theorem matched by syntactic signature scan (generic or module-scoped uses are verified on the compiled environment by <code>scripts/check_hardness_assumptions.py</code>).</p>`;
    }
    detailEl.innerHTML = html;
    detailEl.querySelectorAll("[data-fid]").forEach((b) => {
      b.onclick = () => { state.mode = "flagships"; state.flagId = b.dataset.fid; render(); syncHash(); };
    });
  }

  function renderFlagshipDetail(f) {
    if (!f) { detailEl.innerHTML = `<p class="empty">Select a construction.</p>`; return; }
    let html = `<h3>${M.esc(f.name)}</h3><p class="small">${M.esc(f.desc)}</p>` +
      `<div class="chips" style="margin:8px 0">` +
      M.pill(`${f.modules} modules`) +
      M.pill(`${f.assumptions.length} assumptions`, "accent") +
      M.pill(`${f.theoremCount} security theorems`, "good") +
      (f.certifiedReductions ? M.pill(`${f.certifiedReductions} certified reduction bridges`, "good") : "") +
      (f.reductionGaps ? M.pill(`${f.reductionGaps} open reduction gaps (#5293)`, "crit") : "") +
      (f.premiseFlags ? M.pill(`${f.premiseFlags} advisory premise notes`, "warn") : "") +
      `</div>`;

    html += `<div class="section-title">Trust base: referenced assumptions (${f.assumptions.length})</div>`;
    if (f.assumptions.length) {
      html += `<ul class="step-list">` + f.assumptions.map((aid) => {
        const a = assumpById[aid];
        const pf = STATUS_PILL[a.status] || (() => M.pill(a.status));
        return `<li><a href="#" data-aid="${M.esc(aid)}"><code>${M.esc(aid)}</code></a> ${pf(a)} ` +
          `<span class="muted">(${M.esc(a.section)})</span></li>`;
      }).join("") + `</ul>`;
    } else {
      html += `<p class="small muted">Information-theoretic, ideal-oracle, or parameter/correctness modules with no computational assumption matched in theorem headers.</p>`;
    }

    html += `<div class="section-title">Security &amp; protocol theorems (${f.theoremCount})</div>`;
    if (f.theoremIds.length) {
      html += `<ul class="step-list">${f.theoremIds.slice(0, 45).map(renderTheoremRow).join("")}</ul>`;
    } else {
      html += `<p class="small muted">No security-named theorem headers referencing an inventory assumption in this subtree yet.</p>`;
    }
    detailEl.innerHTML = html;
    detailEl.querySelectorAll("[data-aid]").forEach((a) => {
      a.onclick = (ev) => {
        ev.preventDefault();
        state.mode = "assumptions";
        state.id = a.dataset.aid;
        state.section = "";
        state.status = "";
        render();
        syncHash();
      };
    });
  }

  function renderBaselines() {
    const proseSecs = sections.filter((s) => s.proseItems && s.proseItems.length);
    const kinds = Object.entries(baselines.reductionsByKind)
      .map(([k, n]) => M.pill(`${k}: ${n}`, k === "gap" ? "crit" : k === "via_certified_program" ? "good" : ""))
      .join(" ");
    let html = `<div class="card"><h3 style="margin-bottom:6px">Advisory audit baselines (tracked honestly under #5293)</h3>` +
      `<p class="small">Per <code>policy/statements.md</code>, an entry in either baseline notes a known item rather than granting clearance: ` +
      `<a href="${M.esc(M.source(baselines.premisesPath))}"><code>${M.esc(baselines.premisesPath)}</code></a> (${M.int(baselines.premisesTotal)} recorded theorem premises) and ` +
      `<a href="${M.esc(M.source(baselines.reductionsPath))}"><code>${M.esc(baselines.reductionsPath)}</code></a> (${M.int(baselines.reductionsTotal)} recorded reductions).</p>` +
      `<div class="chips" style="margin:10px 0">${kinds}</div>`;
    if (baselines.reductionGaps.length) {
      html += `<div class="section-title">Open reduction-witness gaps (${baselines.reductionGaps.length})</div>` +
        `<table class="static-table"><thead><tr><th>Reduction declaration</th><th>Module</th><th>Audit note</th></tr></thead><tbody>` +
        baselines.reductionGaps.map((g) =>
          `<tr><td class="name"><code>${M.esc(g.decl)}</code></td>` +
          `<td class="name"><a href="${M.esc(M.source(g.module))}"><code>${M.esc(g.module.replace("CslibFrontier/Crypto/", ""))}</code></a></td>` +
          `<td class="small">${M.esc(g.why)}</td></tr>`
        ).join("") + `</tbody></table>`;
    }
    proseSecs.forEach((ps) => {
      html += `<div class="section-title">${M.esc(ps.title)} (game experiment definitions, no hardness claim yet)</div><ul class="step-list">` +
        ps.proseItems.map((it) =>
          `<li><strong>${M.esc(it.title)}</strong> (<a href="${M.esc(M.source(inventoryPath, it.line))}">L${it.line}</a>): ${M.esc(it.summary)}</li>`
        ).join("") + `</ul>`;
    });
    html += `</div>`;
    basePanel.innerHTML = html;
  }

  function matchesStatus(a) {
    const s = state.status;
    if (!s) return true;
    if (s === "standard" || s === "novel" || s === "vocabulary") return a.status === s;
    if (s === "verified") return a.locatorVerified;
    if (s === "unverified") return a.locatorUnverified;
    if (s === "nonvac") return a.hasNonvacuity;
    if (s === "no-nonvac") return !a.hasNonvacuity;
    return true;
  }

  function render() {
    document.querySelectorAll("#mode button").forEach((b) => {
      b.setAttribute("aria-pressed", String(b.dataset.mode === state.mode));
    });
    secSel.hidden = state.mode !== "assumptions";
    statusSel.hidden = state.mode !== "assumptions";
    secSel.value = state.section;
    statusSel.value = state.status;

    if (state.mode === "baselines") {
      explorerEl.hidden = true;
      basePanel.hidden = false;
      countEl.textContent = `${M.int(baselines.premisesTotal)} premise-baseline entries · ${M.int(baselines.reductionsTotal)} reduction-baseline entries`;
      renderBaselines();
      return;
    }
    explorerEl.hidden = false;
    basePanel.hidden = true;
    const q = state.q.trim().toLowerCase();

    if (state.mode === "assumptions") {
      const rows = assumptions.filter((a) => {
        if (state.section && a.section !== state.section) return false;
        if (!matchesStatus(a)) return false;
        if (!q) return true;
        return a.id.toLowerCase().includes(q) || a.section.toLowerCase().includes(q) ||
          a.source.toLowerCase().includes(q) || a.deviations.toLowerCase().includes(q) ||
          a.flagships.join(" ").toLowerCase().includes(q);
      });
      countEl.textContent = `${M.int(rows.length)} of ${M.int(assumptions.length)} assumptions`;
      if (rows.length && !rows.some((r) => r.id === state.id)) state.id = rows[0].id;
      listEl.innerHTML = `<table><thead><tr><th>Assumption</th><th>Status</th><th class="r">Non-vac</th><th class="r">Thms</th></tr></thead><tbody>` +
        rows.map((a) => {
          const st = a.status === "standard" ? (a.locatorUnverified ? M.pill("std*", "warn") : M.pill("std", "good"))
            : a.status === "novel" ? M.pill("novel", "warn") : M.pill("vocab");
          return `<tr data-id="${M.esc(a.id)}" aria-selected="${a.id === state.id}">` +
            `<td class="name"><code>${M.esc(a.id)}</code><div class="small muted">${M.esc(a.section)}</div></td>` +
            `<td>${st}</td>` +
            `<td class="r">${a.hasNonvacuity ? "✓" : "—"}</td>` +
            `<td class="r">${a.theoremCount}</td></tr>`;
        }).join("") + `</tbody></table>`;
      listEl.querySelectorAll("tbody tr").forEach((tr) => {
        tr.onclick = () => { state.id = tr.dataset.id; render(); syncHash(); };
      });
      renderAssumptionDetail(rows.find((r) => r.id === state.id) || rows[0]);
    } else {
      const rows = flagships.filter((f) =>
        !q || f.name.toLowerCase().includes(q) || f.desc.toLowerCase().includes(q) ||
        f.assumptions.some((a) => a.toLowerCase().includes(q))
      );
      countEl.textContent = `${M.int(rows.length)} flagship construction families`;
      if (rows.length && !rows.some((r) => r.id === state.flagId)) state.flagId = rows[0].id;
      listEl.innerHTML = `<table><thead><tr><th>Construction</th><th class="r">Mods</th><th class="r">Assump</th><th class="r">Thms</th></tr></thead><tbody>` +
        rows.map((f) =>
          `<tr data-fid="${M.esc(f.id)}" aria-selected="${f.id === state.flagId}">` +
          `<td class="name"><strong>${M.esc(f.name)}</strong><div class="small muted">${M.esc(f.desc)}</div></td>` +
          `<td class="r">${f.modules}</td>` +
          `<td class="r">${f.assumptions.length}</td>` +
          `<td class="r">${f.theoremCount}</td></tr>`
        ).join("") + `</tbody></table>`;
      listEl.querySelectorAll("tbody tr").forEach((tr) => {
        tr.onclick = () => { state.flagId = tr.dataset.fid; render(); syncHash(); };
      });
      renderFlagshipDetail(rows.find((r) => r.id === state.flagId) || rows[0]);
    }
  }

  function syncHash() {
    M.setHash({
      mode: state.mode !== "assumptions" ? state.mode : "",
      id: state.mode === "assumptions" ? state.id : (state.mode === "flagships" ? state.flagId : ""),
      section: state.section,
      status: state.status,
      q: state.q,
    });
  }

  document.querySelectorAll("#mode button").forEach((b) => {
    b.onclick = () => { state.mode = b.dataset.mode; render(); syncHash(); };
  });
  secSel.onchange = () => { state.section = secSel.value; render(); syncHash(); };
  statusSel.onchange = () => { state.status = statusSel.value; render(); syncHash(); };
  qInput.oninput = () => { state.q = qInput.value; render(); syncHash(); };

  const h = M.getHash();
  if (["assumptions", "flagships", "baselines"].includes(h.mode)) state.mode = h.mode;
  if (state.mode === "flagships" && h.id && M.has(flagById, h.id)) state.flagId = h.id;
  else if (h.id && M.has(assumpById, h.id)) state.id = h.id;
  if (h.section) state.section = h.section;
  if (h.status) state.status = h.status;
  if (h.q) { state.q = h.q; qInput.value = h.q; }

  renderBipartite();
  render();
})();
