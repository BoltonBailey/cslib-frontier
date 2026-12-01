// Live Landmark Blueprints & Roadmap Explorer (`maps/blueprints.html`).
"use strict";

(() => {
  M.header("Blueprints");
  const { landmarks, optional, programs, landedShowcase, areas, stats } = M.data;

  M.tiles(document.getElementById("tiles"), [
    ["Priority landmarks", stats.landmarks, "Ordered queue in ROADMAP.md"],
    ["Optional mega-projects", stats.optional, "Babai GI · CSP · QIP · MIP*"],
    ["Active programs", stats.programs, "Cross-cutting tracks"],
    ["Area roadmap files", stats.areas, "Under roadmap/*.md"],
    ["Open directions", stats.directions, "Scoped target theorems"],
    ["Linked GitHub issues", stats.distinctIssues, "Jump straight to task records"],
  ]);

  const issueLinks = (arr) => arr.map((n) =>
    `<a class="pill accent" href="${M.esc(M.issue(n))}">#${n}</a>`
  ).join(" ");

  // 1. Priority landmark cards.
  document.getElementById("landmarks").innerHTML = landmarks.map((lm) =>
    `<div class="card bp-card" id="lm-${lm.rank}">` +
    `<div style="display:flex;justify-content:space-between;gap:8px;align-items:baseline">` +
    `<strong>#${lm.rank}. ${M.inlineCode(lm.title)}</strong>${issueLinks(lm.issues)}</div>` +
    (lm.scope ? `<p>${M.inlineCode(lm.scope)}</p>` : "") +
    `<div class="bp-foot">` +
    (lm.modules ? M.pill(`Nearby subtree: ${M.int(lm.modules)} mods · ${M.int(lm.theorems)} thms`) : "") +
    `<a href="${M.esc(M.source("ROADMAP.md", lm.line))}">ROADMAP</a>` +
    `<a href="${M.esc(M.source(lm.roadmapTarget.split("#")[0]))}">${M.esc(lm.roadmapTarget.split("#")[0])}</a>` +
    `</div></div>`
  ).join("");

  // 2. Major already-landed subtrees showcase.
  document.getElementById("showcase").innerHTML = landedShowcase.map((sc) =>
    `<div class="card bp-card">` +
    `<strong>${M.inlineCode(sc.title)}</strong>` +
    `<p>${M.inlineCode(sc.desc)}</p>` +
    `<div class="bp-foot">` +
    M.pill(`${M.int(sc.modules)} modules`, "good") +
    M.pill(`${M.int(sc.theorems)} theorems`, "good") +
    `<a href="${M.esc(M.tree(sc.primary))}">Browse source</a>` +
    `</div></div>`
  ).join("");

  // 3. Optional mega-projects.
  document.getElementById("optional").innerHTML = optional.map((op) =>
    `<div class="card bp-card">` +
    `<strong>${M.inlineCode(op.title)}</strong>` +
    (op.scale ? `<div>${M.pill(op.scale, "warn")}</div>` : "") +
    `<p>${M.inlineCode(op.summary)}</p>` +
    `<div class="bp-foot">${issueLinks(op.issues)}` +
    (op.modules ? M.pill(`Foundation subtree: ${op.modules} mods · ${op.theorems} thms`) : "") +
    `<a href="${M.esc(M.source("ROADMAP.md", op.line))}">ROADMAP#L${op.line}</a></div></div>`
  ).join("");

  // 4. Active programs table.
  document.getElementById("programs").innerHTML =
    `<div class="table-wrap"><table class="static-table"><thead><tr><th>Program</th><th>Scope</th><th>Issues</th><th class="r">Subtree</th></tr></thead><tbody>` +
    programs.map((p) =>
      `<tr><td class="name"><strong>${M.inlineCode(p.name)}</strong></td>` +
      `<td class="small">${M.inlineCode(p.desc)}</td>` +
      `<td>${issueLinks(p.issues)}</td>` +
      `<td class="r small">${p.modules ? `${M.int(p.modules)} mods` : "repo-wide"}</td></tr>`
    ).join("") + `</tbody></table></div>`;

  // 5. Flatten area directions for interactive explorer.
  const allDirs = [];
  areas.forEach((a, ai) => {
    a.directions.forEach((d, di) => {
      allDirs.push({
        uid: `${a.id}:${di}`,
        areaId: a.id,
        areaTitle: a.title,
        areaColor: M.colorAt(ai),
        areaModules: a.landedModules,
        areaTheorems: a.landedTheorems,
        areaSubtrees: a.subtrees,
        ...d,
      });
    });
  });

  const state = { area: "", q: "", uid: allDirs[0] ? allDirs[0].uid : "" };
  const chipHost = document.getElementById("area-chips");
  chipHost.innerHTML =
    `<button type="button" class="chip" data-area="" aria-pressed="true">All areas (${allDirs.length})</button>` +
    areas.map((a, i) =>
      `<button type="button" class="chip" data-area="${M.esc(a.id)}" aria-pressed="false">` +
      `<span class="key" style="background:${M.colorAt(i)}"></span>${M.esc(a.title)} (${a.directionCount})</button>`
    ).join("");

  const qInput = document.getElementById("q");
  const listEl = document.getElementById("list");
  const detailEl = document.getElementById("detail");
  const countEl = document.getElementById("count");

  function renderDetail(d) {
    if (!d) { detailEl.innerHTML = `<p class="empty">No matching roadmap direction.</p>`; return; }
    let html = `<h3>${M.inlineCode(d.title)}</h3>` +
      `<div class="chips" style="margin:6px 0">${M.pill(d.areaTitle, "accent", d.areaColor)} ${M.pill(d.section)}</div>` +
      `<div class="links"><a href="${M.esc(M.source(d.file, d.line))}"><code>${M.esc(d.file)}#L${d.line}</code></a></div>` +
      `<p class="small">${M.inlineCode(d.summary)}</p>`;
    if (d.issues.length) {
      html += `<div class="section-title">Tracking issues</div><div class="chips">${issueLinks(d.issues)}</div>`;
    } else {
      html += `<p class="small muted">No tracking issue linked yet — search existing issues before opening a claim.</p>`;
    }
    if (d.areaSubtrees.length) {
      html += `<div class="section-title">Existing area footprint (${M.int(d.areaModules)} modules · ${M.int(d.areaTheorems)} theorems)</div>` +
        `<div class="chips">${d.areaSubtrees.map((s) => `<a class="chip" href="${M.esc(M.tree(s))}"><code>${M.esc(s)}</code></a>`).join("")}</div>`;
    }
    detailEl.innerHTML = html;
  }

  function render() {
    chipHost.querySelectorAll("button").forEach((b) => {
      b.setAttribute("aria-pressed", String(b.dataset.area === state.area));
    });
    const q = state.q.trim().toLowerCase().replace(/^#/, "");
    const rows = allDirs.filter((d) => {
      if (state.area && d.areaId !== state.area) return false;
      if (!q) return true;
      return d.title.toLowerCase().includes(q) || d.summary.toLowerCase().includes(q) ||
        d.section.toLowerCase().includes(q) || d.issues.some((n) => String(n) === q || String(n).includes(q));
    });
    countEl.textContent = `${M.int(rows.length)} of ${M.int(allDirs.length)} open roadmap directions`;
    if (rows.length && !rows.some((r) => r.uid === state.uid)) state.uid = rows[0].uid;

    listEl.innerHTML = `<table><thead><tr><th>Direction</th><th>Area / Section</th><th>Issues</th></tr></thead><tbody>` +
      rows.map((d) =>
        `<tr data-uid="${M.esc(d.uid)}" aria-selected="${d.uid === state.uid}">` +
        `<td class="name"><strong>${M.inlineCode(d.title)}</strong></td>` +
        `<td class="small">${M.esc(d.areaTitle)}<div class="muted">${M.esc(d.section)}</div></td>` +
        `<td>${d.issues.slice(0, 2).map((n) => `#${n}`).join(", ") || "—"}</td></tr>`
      ).join("") + `</tbody></table>`;
    listEl.querySelectorAll("tbody tr").forEach((tr) => {
      tr.onclick = () => { state.uid = tr.dataset.uid; render(); syncHash(); };
    });
    renderDetail(rows.find((r) => r.uid === state.uid) || rows[0]);
  }

  function syncHash() {
    M.setHash({ area: state.area, id: state.uid, q: state.q });
  }

  chipHost.querySelectorAll("button").forEach((b) => {
    b.onclick = () => { state.area = b.dataset.area; render(); syncHash(); };
  });
  qInput.oninput = () => { state.q = qInput.value; render(); syncHash(); };

  function applyHash() {
    const h = M.getHash();
    state.area = (h.area && areas.some((a) => a.id === h.area)) ? h.area : "";
    state.q = h.q || "";
    qInput.value = state.q;
    state.uid = (h.id && allDirs.some((d) => d.uid === h.id)) ? h.id : (allDirs[0] ? allDirs[0].uid : "");
    if (h.landmark) {
      const el = document.getElementById(`lm-${h.landmark}`);
      if (el) el.scrollIntoView({ behavior: "smooth", block: "center" });
    } else if (location.hash === "#programs") {
      const el = document.getElementById("programs");
      if (el) el.scrollIntoView({ behavior: "smooth", block: "start" });
    }
  }

  applyHash();
  render();
  window.addEventListener("hashchange", () => { applyHash(); render(); });
})();
