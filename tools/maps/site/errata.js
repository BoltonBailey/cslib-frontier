// Textbook & Draft Errata Caught in Lean Showcase (`maps/errata.html`).
"use strict";

(() => {
  M.header("Errata");
  const { books, entries, defectKinds, stats } = M.data;

  M.tiles(document.getElementById("tiles"), [
    ["Source defects documented", stats.total, `Across ${stats.books} audit files`],
    ["Corrected & proved in Lean", stats.corrected, "Covered with repaired statement"],
    ["Open / unformalized issues", stats.sourceIssue, "False, underspecified or open"],
    ["With test / counterexample", stats.counterexamples, "Checked witnesses in suite"],
    ["Linked to Lean artifacts", stats.withLeanLinks, "Theorems or test modules"],
  ]);

  const state = {
    book: "",
    disp: "",
    kind: "",
    q: "",
    id: entries[0] ? `${entries[0].book}:${entries[0].id}` : "",
  };

  // Source audit summary cards (with tracking issues #4771, #4781, etc.).
  document.getElementById("book-cards").innerHTML = books.map((b, i) =>
    `<div class="card bp-card">` +
    `<strong><span class="key" style="background:${M.colorAt(i)};margin-right:6px"></span>${M.esc(b.title)}</strong>` +
    `<div class="chips" style="margin:4px 0">` +
    M.pill(`${b.count} defect${b.count === 1 ? "" : "s"}`) +
    M.pill(`${b.corrected} corrected`, "good") +
    M.pill(`${b.sourceIssue} source issue`, "warn") +
    `</div>` +
    `<div class="bp-foot">` +
    b.trackingIssues.map((n) => `<a class="pill accent" href="${M.esc(M.issue(n))}">#${n}</a>`).join(" ") +
    `<a href="${M.esc(M.source(b.file))}">Audit file</a>` +
    `<a href="#" data-filter-book="${M.esc(b.id)}">Filter</a></div></div>`
  ).join("");

  const bookSel = document.getElementById("book-sel");
  bookSel.innerHTML = `<option value="">All ${books.length} audit files</option>` +
    books.map((b) => `<option value="${M.esc(b.id)}">${M.esc(b.title)} (${b.count})</option>`).join("");

  const kindSel = document.getElementById("kind-sel");
  kindSel.innerHTML = `<option value="">All defect categories</option>` +
    defectKinds.map((k) => `<option value="${M.esc(k.kind)}">${M.esc(k.kind)} (${k.count})</option>`).join("");

  const dispSel = document.getElementById("disp-sel");
  const qInput = document.getElementById("q");
  const listEl = document.getElementById("list");
  const detailEl = document.getElementById("detail");
  const countEl = document.getElementById("count");

  function renderDetail(e) {
    if (!e) { detailEl.innerHTML = `<p class="empty">No matching audit entry.</p>`; return; }
    const isCorr = e.disposition === "Covered, source corrected";
    let html = `<h3>${M.esc(e.id)}${e.itemTitle && !e.itemTitle.endsWith(e.id) ? ` — ${M.esc(e.itemTitle)}` : ""}</h3>` +
      `<div class="small muted">${M.esc(e.bookTitle)}${e.pages ? ` · page (printed / PDF): ${M.esc(e.pages)}` : ""}</div>` +
      `<div class="chips" style="margin:8px 0">` +
      M.pill(e.disposition, isCorr ? "good" : "warn") +
      M.pill(e.defectKind) +
      (e.hasCounterexample ? M.pill("counterexample / test", "crit") : "") +
      `</div>` +
      `<div class="links">` +
      `<a href="${M.esc(M.source(e.file, e.line))}"><code>${M.esc(e.file)}#L${e.line}</code></a>` +
      e.issues.map((n) => `<a href="${M.esc(M.issue(n))}">Issue #${n}</a>`).join("") +
      `</div>` +
      `<div class="section-title">Audit diagnosis &amp; corrected endpoint</div>` +
      `<div class="callout ${isCorr ? "good" : ""}">${M.esc(e.note)}</div>`;

    if (e.theorems.length) {
      html += `<div class="section-title">Referenced Lean declarations</div><ul class="step-list">` +
        e.theorems.map((t) =>
          `<li>${t.apiHref ? `<a href="${M.esc(t.apiHref)}"><code>${M.esc(t.name)}</code></a>` : `<code>${M.esc(t.name)}</code>`}</li>`
        ).join("") + `</ul>`;
    }
    if (e.files.length) {
      html += `<div class="section-title">Lean modules &amp; counterexample tests</div><ul class="step-list">` +
        e.files.map((f) =>
          `<li><a href="${M.esc(M.source(f.path))}"><code>${M.esc(f.path)}</code></a> ` +
          `${f.isTest ? M.pill("test / witness", "crit") : `<a href="${M.esc(f.apiHref)}">API</a>`}</li>`
        ).join("") + `</ul>`;
    }
    detailEl.innerHTML = html;
  }

  function render() {
    bookSel.value = state.book;
    dispSel.value = state.disp;
    kindSel.value = state.kind;
    const q = state.q.trim().toLowerCase();
    const rows = entries.filter((e) => {
      if (state.book && e.book !== state.book) return false;
      if (state.disp === "counterexample" && !e.hasCounterexample) return false;
      else if (state.disp && state.disp !== "counterexample" && e.disposition !== state.disp) return false;
      if (state.kind && e.defectKind !== state.kind) return false;
      if (!q) return true;
      return e.id.toLowerCase().includes(q) || e.itemTitle.toLowerCase().includes(q) ||
        e.note.toLowerCase().includes(q) || e.bookTitle.toLowerCase().includes(q) ||
        e.theorems.some((t) => t.name.toLowerCase().includes(q));
    });

    countEl.textContent = `${M.int(rows.length)} of ${M.int(entries.length)} documented source issues`;
    if (rows.length && !rows.some((r) => `${r.book}:${r.id}` === state.id)) {
      state.id = `${rows[0].book}:${rows[0].id}`;
    }

    listEl.innerHTML = `<table><thead><tr><th>Item</th><th>Source</th><th>Status</th></tr></thead><tbody>` +
      rows.map((e) => {
        const key = `${e.book}:${e.id}`;
        const ok = e.disposition === "Covered, source corrected";
        return `<tr data-key="${M.esc(key)}" aria-selected="${key === state.id}">` +
          `<td class="name"><strong>${M.esc(e.id)}</strong>` +
          (e.itemTitle && !e.itemTitle.startsWith("Exercise ") && !e.itemTitle.startsWith("Result ")
            ? `<div class="small muted">${M.esc(e.itemTitle)}</div>` : "") + `</td>` +
          `<td class="small">${M.esc(e.bookTitle.replace(" (2007 draft)", ""))}</td>` +
          `<td>${ok ? M.pill("corrected", "good") : M.pill("source issue", "warn")}` +
          `${e.hasCounterexample ? " " + M.pill("witness", "crit") : ""}</td></tr>`;
      }).join("") + `</tbody></table>`;

    listEl.querySelectorAll("tbody tr").forEach((tr) => {
      tr.onclick = () => { state.id = tr.dataset.key; render(); syncHash(); };
    });
    renderDetail(rows.find((r) => `${r.book}:${r.id}` === state.id) || rows[0]);
  }

  function syncHash() {
    M.setHash({ id: state.id, book: state.book, disp: state.disp, kind: state.kind, q: state.q });
  }

  document.querySelectorAll("[data-filter-book]").forEach((a) => {
    a.onclick = (ev) => {
      ev.preventDefault();
      state.book = state.book === a.dataset.filterBook ? "" : a.dataset.filterBook;
      render();
      syncHash();
    };
  });
  bookSel.onchange = () => { state.book = bookSel.value; render(); syncHash(); };
  dispSel.onchange = () => { state.disp = dispSel.value; render(); syncHash(); };
  kindSel.onchange = () => { state.kind = kindSel.value; render(); syncHash(); };
  qInput.oninput = () => { state.q = qInput.value; render(); syncHash(); };

  const validBooks = new Set(books.map((b) => b.id));
  const validKinds = new Set(defectKinds.map((k) => k.kind));
  const validDisps = new Set(["Covered, source corrected", "Source issue", "counterexample"]);
  function applyHash() {
    const h = M.getHash();
    state.book = (h.book && validBooks.has(h.book)) ? h.book : "";
    state.disp = (h.disp && validDisps.has(h.disp)) ? h.disp : "";
    state.kind = (h.kind && validKinds.has(h.kind)) ? h.kind : "";
    state.q = h.q || "";
    qInput.value = state.q;
    state.id = (h.id && entries.some((e) => `${e.book}:${e.id}` === h.id))
      ? h.id : (entries[0] ? `${entries[0].book}:${entries[0].id}` : "");
  }

  applyHash();
  render();
  window.addEventListener("hashchange", () => { applyHash(); render(); });
})();
