// Algorithms & Data Structures Bound Atlas (`maps/algorithms.html`).
"use strict";

(() => {
  M.header("Algorithms");
  const { entries, models, domains, modelCounts, bib, clis, stats } = M.data;
  const domainLabel = Object.fromEntries(domains.map((d) => [d.id, d.label]));
  const modelColor = Object.fromEntries(models.map((m, i) => [m, M.colorAt(i)]));

  M.tiles(document.getElementById("tiles"), [
    ["Algorithm & DS packages", stats.packages, `${M.int(stats.modules)} Lean modules`],
    ["Public theorems", stats.theorems, "Correctness, query & machine bounds"],
    ["Word-RAM certified", stats.wordRamPackages, "Exact instruction-count model"],
    ["Cited papers", stats.papers, "Resolved in references.bib"],
    ["Compiled CLIs", stats.clis, "cdcl · lrat_check · veripb_elab · pb_graph"],
  ]);

  // Compiled verification CLI banner cards.
  document.getElementById("cli-cards").innerHTML = clis.map((c) => {
    const owner = entries.find((e) => e.cli && e.cli.exe === c.exe);
    return `<div class="card bp-card">` +
      `<div style="display:flex;justify-content:space-between;gap:8px;align-items:center">` +
      `<strong><code>${M.esc(c.exe)}</code></strong>${M.pill("Compiled CLI", "good")}</div>` +
      `<p>${M.esc(c.desc)}</p>` +
      `<div class="small"><code>${M.esc(c.cmd)}</code></div>` +
      `<div class="bp-foot"><a href="${M.esc(M.source(c.script))}">Entrypoint</a>` +
      (owner ? `<a href="#" data-pick="${M.esc(owner.id)}">Inspect package (${owner.modules} mods)</a>` : "") +
      `</div></div>`;
  }).join("");

  const state = {
    model: "",
    domain: "",
    sort: "theorems",
    cliOnly: false,
    q: "",
    id: entries[0] ? entries[0].id : "",
  };

  // Execution model chips.
  const chipHost = document.getElementById("model-chips");
  chipHost.innerHTML =
    `<button type="button" class="chip" data-model="" aria-pressed="true">All models (${entries.length})</button>` +
    models.filter((m) => modelCounts[m] > 0).map((m) =>
      `<button type="button" class="chip" data-model="${M.esc(m)}" aria-pressed="false">` +
      `<span class="key" style="background:${modelColor[m]}"></span>${M.esc(m)} (${modelCounts[m]})</button>`
    ).join("");

  const domSel = document.getElementById("domain-sel");
  domSel.innerHTML = `<option value="">All ${domains.length} domains</option>` +
    domains.filter((d) => d.count > 0).map((d) =>
      `<option value="${M.esc(d.id)}">${M.esc(d.label)} (${d.count})</option>`
    ).join("");

  const sortSel = document.getElementById("sort-sel");
  const cliChk = document.getElementById("cli-only");
  const qInput = document.getElementById("q");
  const listEl = document.getElementById("list");
  const detailEl = document.getElementById("detail");
  const countEl = document.getElementById("count");

  function renderDetail(e) {
    if (!e) { detailEl.innerHTML = `<p class="empty">No matching algorithm or data-structure package.</p>`; return; }
    let html = `<h3>${M.esc(e.title)}</h3>` +
      `<div class="small muted"><code>CslibFrontier/${M.esc(e.id)}</code> · ${e.modules} module${e.modules === 1 ? "" : "s"} · ${M.int(e.theorems)} theorems · ${M.int(e.defs)} definitions</div>` +
      `<div class="chips" style="margin:8px 0">` +
      M.pill(e.model, "accent", modelColor[e.model]) +
      e.alsoModels.map((m) => M.pill(`+ ${m}`, "", modelColor[m])).join("") +
      M.pill(domainLabel[e.domain] || e.domain) +
      (e.cli ? M.pill(`CLI: ${e.cli.exe}`, "good") : "") +
      `</div>` +
      `<div class="links">` +
      `<a href="${M.esc(e.apiHref)}">Primary API page</a>` +
      `<a href="${M.esc(M.source(e.primaryModule))}">Primary source</a>` +
      (e.folder ? `<a href="${M.esc(M.tree(e.folder))}">Browse folder</a>` : "") +
      (e.guide ? `<a href="${M.esc(e.guide.href)}">Guide: ${M.esc(e.guide.title)}</a>` : "") +
      `</div>`;

    if (e.cli) {
      html += `<div class="callout good"><strong>Executable CLI:</strong> <code>${M.esc(e.cli.cmd)}</code> — ${M.esc(e.cli.desc)} (<a href="${M.esc(M.source(e.cli.script))}"><code>${M.esc(e.cli.script)}</code></a>).</div>`;
    }
    if (e.summary) html += `<p class="small">${M.esc(e.summary)}</p>`;

    if (e.headlines.length) {
      html += `<div class="section-title">Main theorems &amp; declarations</div><ul class="step-list">` +
        e.headlines.map((hl) =>
          `<li><a href="${M.esc(hl.apiHref)}"><code>${M.esc(hl.decl)}</code></a>` +
          (hl.line ? ` · <a href="${M.esc(M.source(hl.module, hl.line))}">L${hl.line}</a>` : "") +
          (hl.desc ? ` — <span class="small">${M.esc(hl.desc)}</span>` : "") + `</li>`
        ).join("") + `</ul>`;
    }

    if (e.citations.length) {
      html += `<div class="section-title">Cited literature (${e.citations.length})</div><ul class="step-list">` +
        e.citations.map((ck) => {
          const b = M.has(bib, ck) ? bib[ck] : null;
          if (!b) return `<li><code>[${M.esc(ck)}]</code></li>`;
          const title = M.safeHttpUrl(b.url)
            ? `<a href="${M.esc(b.url)}" rel="noopener noreferrer">${M.esc(b.title)}</a>`
            : M.esc(b.title);
          const note = b.note && (b.note.toLowerCase().includes("not peer") || b.note.toLowerCase().includes("not checked"))
            ? ` <span class="pill warn">${M.esc(b.note)}</span>` : "";
          return `<li><code>[${M.esc(ck)}]</code> ${M.esc(b.author)}${b.year ? ` (${M.esc(b.year)})` : ""}: <em>${title}</em>${note}</li>`;
        }).join("") + `</ul>`;
    }
    detailEl.innerHTML = html;
  }

  function render() {
    chipHost.querySelectorAll("button").forEach((b) => {
      b.setAttribute("aria-pressed", String(b.dataset.model === state.model));
    });
    domSel.value = state.domain;
    sortSel.value = state.sort;
    cliChk.checked = state.cliOnly;

    const q = state.q.trim().toLowerCase();
    const rows = entries.filter((e) => {
      if (state.model && e.model !== state.model && !e.alsoModels.includes(state.model)) return false;
      if (state.domain && e.domain !== state.domain) return false;
      if (state.cliOnly && !e.cli) return false;
      if (!q) return true;
      const citeBlob = e.citations.map((k) => M.has(bib, k) ? `${k} ${bib[k].author} ${bib[k].title}` : k).join(" ").toLowerCase();
      return e.name.toLowerCase().includes(q) || e.title.toLowerCase().includes(q) ||
        e.id.toLowerCase().includes(q) || e.summary.toLowerCase().includes(q) ||
        (e.cli && e.cli.exe.toLowerCase().includes(q)) || citeBlob.includes(q);
    });

    rows.sort((a, b) => {
      if (state.sort === "modules") return b.modules - a.modules || b.theorems - a.theorems;
      if (state.sort === "papers") return b.citations.length - a.citations.length || b.theorems - a.theorems;
      if (state.sort === "name") return a.name.localeCompare(b.name);
      return b.theorems - a.theorems || b.modules - a.modules;
    });

    const modSum = rows.reduce((s, e) => s + e.modules, 0);
    countEl.textContent = `${M.int(rows.length)} packages (${M.int(modSum)} modules)`;
    if (rows.length && !rows.some((r) => r.id === state.id)) state.id = rows[0].id;

    listEl.innerHTML = `<table><thead><tr><th>Package</th><th>Execution model</th><th class="r">Mods</th><th class="r">Thms</th></tr></thead><tbody>` +
      rows.map((e) =>
        `<tr data-id="${M.esc(e.id)}" aria-selected="${e.id === state.id}">` +
        `<td class="name"><strong>${M.esc(e.name)}</strong>` +
        (e.cli ? ` ${M.pill(e.cli.exe, "good")}` : "") +
        `<div class="small muted">${M.esc(e.title !== e.name ? e.title : e.id)}</div></td>` +
        `<td>${M.pill(e.model, "", modelColor[e.model])}</td>` +
        `<td class="r">${e.modules}</td>` +
        `<td class="r">${M.int(e.theorems)}</td></tr>`
      ).join("") + `</tbody></table>`;

    listEl.querySelectorAll("tbody tr").forEach((tr) => {
      tr.onclick = () => { state.id = tr.dataset.id; render(); syncHash(); };
    });
    renderDetail(rows.find((r) => r.id === state.id) || rows[0]);
  }

  function syncHash() {
    M.setHash({
      id: state.id,
      model: state.model,
      domain: state.domain,
      sort: state.sort !== "theorems" ? state.sort : "",
      cli: state.cliOnly ? "1" : "",
      q: state.q,
    });
  }

  chipHost.querySelectorAll("button").forEach((b) => {
    b.onclick = () => { state.model = b.dataset.model; render(); syncHash(); };
  });
  document.querySelectorAll("[data-pick]").forEach((a) => {
    a.onclick = (ev) => {
      ev.preventDefault();
      state.model = ""; state.domain = ""; state.q = ""; state.cliOnly = false;
      state.id = a.dataset.pick;
      qInput.value = "";
      render();
      syncHash();
    };
  });
  domSel.onchange = () => { state.domain = domSel.value; render(); syncHash(); };
  sortSel.onchange = () => { state.sort = sortSel.value; render(); syncHash(); };
  cliChk.onchange = () => { state.cliOnly = cliChk.checked; render(); syncHash(); };
  qInput.oninput = () => { state.q = qInput.value; render(); syncHash(); };

  const validDomains = new Set(domains.map((d) => d.id));
  const validSorts = new Set(["theorems", "modules", "papers", "name"]);
  function applyHash() {
    const h = M.getHash();
    state.model = (h.model && models.includes(h.model)) ? h.model : "";
    state.domain = (h.domain && validDomains.has(h.domain)) ? h.domain : "";
    state.sort = (h.sort && validSorts.has(h.sort)) ? h.sort : "theorems";
    state.cliOnly = h.cli === "1";
    state.q = h.q || "";
    qInput.value = state.q;
    state.id = (h.id && entries.some((e) => e.id === h.id)) ? h.id : (entries[0] ? entries[0].id : "");
  }

  applyHash();
  render();
  window.addEventListener("hashchange", () => { applyHash(); render(); });
})();
