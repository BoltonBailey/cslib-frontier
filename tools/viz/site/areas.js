// Areas: one card per top-level area of CslibFrontier/, with sub-area breakdowns,
// growth sparklines, registered results, hub modules, and deep-linkable URL hashes.
"use strict";
(() => {
  const { data, meta, int, human, esc, key, signed } = V;
  V.header("Areas");
  const M = data.modules, F = {};
  M.fields.forEach((f, i) => { F[f] = i; });
  const dates = data.daily.dates, rows = data.daily.rows, last = rows.length - 1;
  const results = (data.results && data.results.results) || [];
  const week = data.changes["7"];
  const root = document.getElementById("areas");
  const jumps = document.getElementById("area-jumps");
  const total = Math.max(1, rows[last].area_code.reduce((s, v) => s + v, 0));

  function focusArea(area, updateUrl = false) {
    const el = document.getElementById(`area-${area}`);
    if (!el) return;
    if (jumps) {
      jumps.querySelectorAll("button[data-area]").forEach((b) => {
        b.setAttribute("aria-pressed", String(b.dataset.area === area));
      });
    }
    el.scrollIntoView({ behavior: "smooth", block: "start" });
    el.classList.remove("area-flash");
    void el.offsetWidth;
    el.classList.add("area-flash");
    setTimeout(() => el.classList.remove("area-flash"), 1400);
    if (updateUrl) V.setHash({ area });
  }

  meta.areas.forEach((a, k) => {
    const mods = M.rows.filter((r) => r[F.area] === a);
    if (!mods.length) return;
    const series = rows.map((r) => r.area_code[k] || 0);
    const sum = (f) => mods.reduce((s, r) => s + (r[F[f]] || 0), 0);
    const unused = mods.reduce((s, r) => s + ((r[F.unused] && r[F.unused].length) || 0), 0);
    const names = new Set(mods.map((r) => r[F.name]));
    const resultsHere = results.filter((r) => (r.area ? r.area === a : names.has(r.module)));
    const top = (f, n = 4) => mods.slice().sort((x, y) => y[F[f]] - x[F[f]]).slice(0, n);
    const link = (r) => `<a href="modules.html#m=${encodeURIComponent(r[F.name])}">${esc(r[F.name].replace(/^[^.]+\./, ""))}</a>`;

    if (jumps) {
      const jb = document.createElement("button");
      jb.type = "button";
      jb.className = "chip";
      jb.dataset.area = a;
      jb.setAttribute("aria-pressed", "false");
      jb.innerHTML = `${key(a)}${esc(a)} <span class="muted num" style="margin-left:4px">${int(mods.length)}</span>`;
      jb.onclick = () => focusArea(a, true);
      jumps.appendChild(jb);
    }

    // Group modules by sub-area (`<Area>/<Sub>` or `<Area>` for top-level files).
    const subMap = new Map();
    mods.forEach((r) => {
      const sb = r[F.subarea];
      let cur = subMap.get(sb);
      if (!cur) { cur = { sb, mods: 0, code: 0, thms: 0 }; subMap.set(sb, cur); }
      cur.mods += 1;
      cur.code += r[F.code] || 0;
      cur.thms += r[F.theorems] || 0;
    });
    const subs = [...subMap.values()].sort((x, y) => y.code - x.code || y.mods - x.mods);
    const maxSubCode = Math.max(1, subs[0] ? subs[0].code : 1);

    function renderSubList(all) {
      const shown = all ? subs : subs.slice(0, 7);
      const rowsHtml = shown.map((s) => {
        const isRoot = s.sb === a || s.sb === "(root)";
        const slash = s.sb.indexOf("/");
        const label = isRoot || slash < 0 ? "(top-level)" : s.sb.slice(slash + 1);
        const href = isRoot || slash < 0
          ? `modules.html#area=${encodeURIComponent(a)}`
          : `modules.html#area=${encodeURIComponent(a)}&q=${encodeURIComponent(a + "." + label)}`;
        const w = (100 * s.code / maxSubCode).toFixed(1);
        return `<div class="subarea-row">` +
          `<a href="${href}" title="${esc(s.sb)}: ${int(s.mods)} modules, ${int(s.code)} LOC, ${int(s.thms)} theorems">${esc(label)}</a>` +
          `<div class="subarea-bar"><span style="width:${w}%;background:${V.areaColor(a)}"></span></div>` +
          `<span class="small muted num">${human(s.code)} · ${int(s.mods)}m</span>` +
          `</div>`;
      }).join("");
      const more = !all && subs.length > shown.length
        ? `<button type="button" class="bk-clear-btn sub-more" style="align-self:flex-start;padding:2px 0">+${int(subs.length - shown.length)} more sub-areas</button>`
        : "";
      return rowsHtml + more;
    }

    const resPreview = resultsHere.length
      ? `<div class="section-title">Registered results (${int(resultsHere.length)})</div>` +
        `<div class="namelist" style="flex-direction:column">` +
        resultsHere.slice(0, 4).map((r) =>
          `<a href="results.html#r=${encodeURIComponent(r.id)}" style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap" title="${esc(r.title)}">${esc(r.title)}</a>`
        ).join("") +
        (resultsHere.length > 4
          ? `<a class="small" href="results.html#area=${encodeURIComponent(a)}">All ${int(resultsHere.length)} results in ${esc(a)} →</a>`
          : "") +
        `</div>`
      : "";

    const el = document.createElement("section");
    el.className = "card area-card";
    el.id = `area-${a}`;
    const codeNow = series[last] || sum("code");
    el.innerHTML =
      `<h2 style="margin:0 0 2px;display:flex;align-items:center;justify-content:space-between">` +
      `<span style="display:inline-flex;align-items:center">${key(a)}${esc(a)}</span>` +
      `<a class="small muted" href="#area=${encodeURIComponent(a)}" data-self="${esc(a)}" title="Link to ${esc(a)}">#</a></h2>` +
      `<div class="small num">${(100 * codeNow / total).toFixed(1)}% of library code · ${signed(week.area_code[a] || 0, human)} lines in 7 days</div>` +
      `<div class="tiles" style="grid-template-columns:minmax(0,1fr)"><div class="tile" style="padding:6px 0 0"><div class="value num">${human(codeNow)}</div><div class="label">lines of code</div><svg aria-hidden="true"></svg></div></div>` +
      `<div class="stats" style="grid-template-columns:repeat(3,minmax(0,1fr))">` +
      `<div class="stat"><div class="v num">${int(mods.length)}</div><div class="l">modules</div></div>` +
      `<div class="stat"><div class="v num">${human(sum("theorems"))}</div><div class="l">theorems</div></div>` +
      `<div class="stat"><div class="v num">${human(sum("definitions"))}</div><div class="l">definitions</div></div>` +
      `<div class="stat"><div class="v num"><a href="results.html#area=${encodeURIComponent(a)}">${int(resultsHere.length)}</a></div><div class="l">registered results</div></div>` +
      (M.lean ? `<div class="stat"><div class="v num">${int(unused)}</div><div class="l">unused definitions</div></div>` : `<div class="stat"><div class="v num">${int(subs.length)}</div><div class="l">sub-areas</div></div>`) +
      `<div class="stat"><div class="v num">${int(Math.max(...mods.map((r) => r[F.depth])))}</div><div class="l">deepest chain</div></div></div>` +
      (subs.length > 1 || (subs.length === 1 && subs[0].sb !== "(root)")
        ? `<div class="section-title">Sub-areas (${int(subs.length)})</div><div class="subarea-list">${renderSubList(false)}</div>`
        : "") +
      resPreview +
      `<div class="section-title">Most rebuilt by a change</div><div class="namelist" style="flex-direction:column">${top("reach").map((r) => `<span>${link(r)} <span class="muted num">${int(r[F.reach])}</span></span>`).join("")}</div>` +
      `<div class="section-title">Most changed</div><div class="namelist" style="flex-direction:column">${top("commits").map((r) => `<span>${link(r)} <span class="muted num">${int(r[F.commits])} commits</span></span>`).join("")}</div>` +
      `<div class="area-footer">` +
      `<a href="modules.html#area=${encodeURIComponent(a)}">${int(mods.length)} modules →</a>` +
      (resultsHere.length ? `<a href="results.html#area=${encodeURIComponent(a)}">${int(resultsHere.length)} results →</a>` : "") +
      (a !== "Other" ? `<a href="atlas.html#area=${encodeURIComponent(a)}">Atlas →</a>` : "") +
      `</div>`;
    root.appendChild(el);
    V.sparkline(el.querySelector("svg"), dates, series, int);

    const selfLink = el.querySelector("a[data-self]");
    if (selfLink) {
      selfLink.onclick = (ev) => { ev.preventDefault(); focusArea(a, true); };
    }
    const subWrap = el.querySelector(".subarea-list");
    if (subWrap) {
      const moreBtn = subWrap.querySelector(".sub-more");
      if (moreBtn) {
        moreBtn.onclick = () => { subWrap.innerHTML = renderSubList(true); };
      }
    }
  });

  function applyHash() {
    const h = V.getHash();
    const raw = location.hash.slice(1);
    const target = h.area || (raw.startsWith("area-") ? raw.slice(5) : "");
    if (target && document.getElementById(`area-${target}`)) {
      setTimeout(() => focusArea(target, false), 0);
    } else if (jumps) {
      jumps.querySelectorAll("button[data-area]").forEach((b) => b.setAttribute("aria-pressed", "false"));
    }
  }
  applyHash();
  window.addEventListener("hashchange", applyHash);
})();
