// Interactive zoomable codebase atlas: nested Area -> Sub-area -> Module map on HTML5 <canvas>,
// with pan/scroll/pinch zoom, instant search highlight, colour-by metric selector, toggleable
// cross-subarea and per-module import arcs, inspector card, and URL hash deep-linking.
"use strict";
(() => {
  const { data, meta, int, human, esc, key } = V;
  V.header("Atlas");

  const A = data.atlas || {};
  const AREAS = meta.areas || [];
  const MF = {}, SF = {};
  (A.mod_fields || []).forEach((f, i) => { MF[f] = i; });
  (A.sub_fields || []).forEach((f, i) => { SF[f] = i; });

  const subs = (A.subs || []).map((s, idx) => ({
    idx,
    name: s[SF.name],
    short: s[SF.name] === "(root)" ? "(root)" : s[SF.name].split("/").pop(),
    prefix: s[SF.name] === "(root)" ? "" : s[SF.name].replace(/\//g, ".") + ".",
    areaIdx: s[SF.area],
    area: AREAS[s[SF.area]] || "Other",
    cx: s[SF.cx],
    cy: s[SF.cy],
    r: s[SF.r],
    modules: s[SF.modules],
    code: s[SF.code],
    theorems: s[SF.theorems],
    results: s[SF.results],
  }));

  const rawDeps = A.deps || [];
  const rawImrs = (A.mods || []).map(() => []);
  rawDeps.forEach((ds, i) => ds.forEach((d) => { if (rawImrs[d]) rawImrs[d].push(i); }));

  const mods = (A.mods || []).map((m, idx) => {
    const sb = subs[m[MF.sub]] || { name: "", prefix: "", area: "Other", areaIdx: AREAS.length - 1 };
    const rawName = m[MF.name];
    const name = rawName.startsWith("=") ? rawName.slice(1) : sb.prefix + rawName;
    const leaf = name.split(".").pop();
    const resDecl = m[MF.results_declared] || 0;
    const resRest = m[MF.results_resting] || 0;
    return {
      idx,
      name,
      leaf,
      hay: `${name} ${sb.name}`.toLowerCase(),
      subIdx: m[MF.sub],
      sub: sb.name,
      area: sb.area,
      areaIdx: sb.areaIdx,
      x: m[MF.x],
      y: m[MF.y],
      code: m[MF.code] || 0,
      theorems: m[MF.theorems] || 0,
      commits: m[MF.commits] || 0,
      depth: m[MF.depth] || 0,
      reach: m[MF.reach] || 0,
      resDecl,
      resRest,
      results: resDecl > 0 ? resDecl * 100 + resRest : resRest,
      imports: m[MF.imports] || 0,
      importers: m[MF.importers] || 0,
      baseR: 0.55 + 0.5 * Math.sqrt(Math.min(m[MF.code] || 0, 2400) / 220),
    };
  });
  const byModName = new Map(mods.map((m, i) => [m.name, i]));
  const arcs = A.arcs || [];
  const maxArc = arcs.length ? Math.log1p(arcs[0][2]) : 1;

  // Compute area bounding statistics for country labels & smooth zoom-to-area.
  const areaGroups = AREAS.map((name, ai) => {
    const ms = mods.filter((m) => m.areaIdx === ai);
    if (!ms.length) return { name, ai, count: 0, cx: 0, cy: 0, topY: 0, lo: [0, 0], hi: [0, 0] };
    const xs = ms.map((m) => m.x).sort((a, b) => a - b);
    const ys = ms.map((m) => m.y).sort((a, b) => a - b);
    const q = (arr, p) => arr[Math.min(arr.length - 1, Math.max(0, Math.floor(p * (arr.length - 1))))];
    return {
      name,
      ai,
      count: ms.length,
      code: ms.reduce((s, m) => s + m.code, 0),
      cx: q(xs, 0.5),
      cy: q(ys, 0.5),
      topY: q(ys, 0.97),
      lo: [xs[0], ys[0]],
      hi: [xs[xs.length - 1], ys[ys.length - 1]],
    };
  });

  // ---- Controls & state ---------------------------------------------------------------------
  const canvas = document.getElementById("atlas-canvas");
  const ctx = canvas.getContext("2d");
  const qEl = document.getElementById("q");
  const colorSel = document.getElementById("color");
  const arcsBtn = document.getElementById("arcs-toggle");
  const fitBtn = document.getElementById("fit-btn");
  const statsEl = document.getElementById("stats");
  const areaChips = document.getElementById("area-chips");
  const scaleLegend = document.getElementById("scale-legend");
  const inspector = document.getElementById("inspector");

  const COLOR_MODES = [
    ["area", "Area", null, false],
    ["code", "LOC", (m) => m.code, true],
    ["theorems", "Theorems", (m) => m.theorems, true],
    ["commits", "Commits", (m) => m.commits, true],
    ["depth", "Import depth", (m) => m.depth, false],
    ["results", "Results", (m) => (m.resDecl > 0 ? m.resRest + m.resDecl : m.resRest), true],
  ];
  const COLOR_BY_KEY = Object.fromEntries(COLOR_MODES.map((c) => [c[0], c]));
  colorSel.innerHTML = COLOR_MODES.map(([k, l]) => `<option value="${k}">${esc(l)}</option>`).join("");

  // Precompute max values per metric for fast colour interpolation.
  const metricRange = {};
  COLOR_MODES.forEach(([k, , fn, isLog]) => {
    if (!fn) return;
    let hi = 0;
    for (let i = 0; i < mods.length; i++) {
      const v = fn(mods[i]);
      if (v > hi) hi = v;
    }
    metricRange[k] = { hi: Math.max(1, hi), isLog };
  });

  const state = {
    q: "",
    qRaw: "",
    area: "",
    sub: "",
    color: "area",
    arcs: true,
    sel: null,
    hover: null,
  };

  // Camera: world `(cx, cy)` centred on canvas, `scale` = CSS pixels per world unit.
  const cam = { cx: 0, cy: 0, scale: 10, minScale: 1, maxScale: 400 };
  let W = 800, H = 600, rafPending = false;
  let matchedMask = null;
  let matchedCount = mods.length;

  // Area filter/focus chips.
  areaGroups.forEach((ag) => {
    if (!ag.count || (ag.name === "Other" && ag.count === 0)) return;
    const b = document.createElement("button");
    b.type = "button";
    b.className = "chip";
    b.dataset.area = ag.name;
    b.setAttribute("aria-pressed", "false");
    b.innerHTML = `${key(ag.name)}${esc(ag.name)} <span class="muted num" style="margin-left:4px">${int(ag.count)}</span>`;
    b.onclick = () => {
      if (state.area === ag.name) {
        state.area = "";
        state.sub = "";
        fitBounds(allBounds());
      } else {
        state.area = ag.name;
        state.sub = "";
        fitBounds({ x0: ag.lo[0], y0: ag.lo[1], x1: ag.hi[0], y1: ag.hi[1] });
      }
      syncUi();
      recomputeMatches();
      renderInspector();
      pushHash();
      scheduleDraw();
    };
    areaChips.appendChild(b);
  });

  // ---- Colour palette cache (recomputed on theme change) ------------------------------------
  let palette = null;
  function hexToRgb(hex) {
    const s = hex.trim().replace(/^#/, "");
    if (s.length === 3) return [parseInt(s[0] + s[0], 16), parseInt(s[1] + s[1], 16), parseInt(s[2] + s[2], 16)];
    if (s.length >= 6) return [parseInt(s.slice(0, 2), 16), parseInt(s.slice(2, 4), 16), parseInt(s.slice(4, 6), 16)];
    return [136, 136, 136];
  }
  function mixRgb(a, b, t) {
    return [
      Math.round(a[0] + (b[0] - a[0]) * t),
      Math.round(a[1] + (b[1] - a[1]) * t),
      Math.round(a[2] + (b[2] - a[2]) * t),
    ];
  }
  function rgbStr(c, alpha) {
    return alpha == null ? `rgb(${c[0]},${c[1]},${c[2]})` : `rgba(${c[0]},${c[1]},${c[2]},${alpha})`;
  }

  // Perceptually ordered multi-stop sequential ramps for light and dark surfaces.
  const SEQ_LIGHT = [[205, 226, 251], [96, 165, 240], [37, 106, 191], [132, 62, 184], [225, 75, 56]];
  const SEQ_DARK = [[36, 62, 98], [45, 132, 212], [34, 197, 168], [237, 168, 36], [252, 232, 128]];

  function sampleRamp(stops, t) {
    const x = Math.max(0, Math.min(1, t)) * (stops.length - 1);
    const i = Math.min(stops.length - 2, Math.floor(x));
    return mixRgb(stops[i], stops[i + 1], x - i);
  }

  function refreshPalette() {
    const cs = getComputedStyle(document.documentElement);
    const dark = cs.colorScheme.includes("dark");
    const get = (v) => cs.getPropertyValue(v).trim();
    const bg = dark ? [15, 16, 18] : [246, 245, 241];
    const areaRgb = AREAS.map((a) => hexToRgb(get(V.areaToken(a)) || "#898781"));
    const ramp = dark ? SEQ_DARK : SEQ_LIGHT;
    palette = {
      dark,
      bg: rgbStr(bg),
      bgRgb: bg,
      ink: get("--ink") || (dark ? "#f0efec" : "#0b0b0b"),
      ink2: get("--ink2") || (dark ? "#c3c2b7" : "#52514e"),
      muted: get("--muted") || "#898781",
      focus: get("--focus") || "#3987e5",
      areaRgb,
      areaCss: areaRgb.map((c) => rgbStr(c)),
      subFill: subs.map((s) => rgbStr(areaRgb[s.areaIdx] || [130, 130, 130], dark ? 0.13 : 0.11)),
      subStroke: subs.map((s) => rgbStr(areaRgb[s.areaIdx] || [130, 130, 130], dark ? 0.30 : 0.28)),
      zeroCol: dark ? "rgba(120,120,115,0.45)" : "rgba(165,163,155,0.55)",
      arcBase: dark ? [238, 236, 228] : [55, 58, 66],
      impCol: dark ? "rgba(56,189,248,0.88)" : "rgba(8,125,190,0.82)",
      imrCol: dark ? "rgba(251,169,44,0.88)" : "rgba(217,95,24,0.82)",
      ramp,
    };
    updateScaleLegend();
  }

  function modColor(m) {
    if (state.color === "area") return palette.areaCss[m.areaIdx] || palette.muted;
    const [, , fn, isLog] = COLOR_BY_KEY[state.color];
    const v = fn(m);
    if (v <= 0) return palette.zeroCol;
    const { hi } = metricRange[state.color];
    const t = isLog ? Math.log1p(v) / Math.log1p(hi) : v / hi;
    return rgbStr(sampleRamp(palette.ramp, t));
  }

  function updateScaleLegend() {
    if (!scaleLegend || !palette) return;
    if (state.color === "area") {
      scaleLegend.innerHTML = `<span>Territories: <b>${int(subs.length)}</b> sub-areas in <b>${int(areaGroups.filter((g) => g.count && g.name !== "Other").length)}</b> areas · scroll to zoom</span>`;
      return;
    }
    const [k, label, , isLog] = COLOR_BY_KEY[state.color];
    const { hi } = metricRange[k];
    const cssStops = palette.ramp.map((c, i) => `${rgbStr(c)} ${Math.round((100 * i) / (palette.ramp.length - 1))}%`).join(",");
    const extra = k === "results" ? " (★ ring = states a result)" : "";
    scaleLegend.innerHTML =
      `<span><b>${esc(label)}</b>${isLog ? " (log)" : ""}</span>` +
      `<span class="num">0</span>` +
      `<span class="atlas-ramp" style="background:linear-gradient(90deg,${cssStops})"></span>` +
      `<span class="num">${human(hi)}${esc(extra)}</span>`;
  }

  // ---- Bounds & camera transforms -----------------------------------------------------------
  function allBounds() {
    if (!mods.length) return { x0: -10, y0: -10, x1: 10, y1: 10 };
    let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
    for (let i = 0; i < mods.length; i++) {
      const m = mods[i];
      if (m.x < x0) x0 = m.x;
      if (m.x > x1) x1 = m.x;
      if (m.y < y0) y0 = m.y;
      if (m.y > y1) y1 = m.y;
    }
    return { x0, y0, x1, y1 };
  }

  function fitBounds(b, pad = 0.86) {
    const dx = Math.max(1.5, b.x1 - b.x0);
    const dy = Math.max(1.5, b.y1 - b.y0);
    cam.cx = (b.x0 + b.x1) / 2;
    cam.cy = (b.y0 + b.y1) / 2;
    cam.scale = Math.max(cam.minScale, Math.min(cam.maxScale, Math.min((W * pad) / dx, (H * pad) / dy)));
  }

  const sx = (wx) => (wx - cam.cx) * cam.scale + W / 2;
  const sy = (wy) => H / 2 - (wy - cam.cy) * cam.scale;
  const wxOf = (px) => (px - W / 2) / cam.scale + cam.cx;
  const wyOf = (py) => (H / 2 - py) / cam.scale + cam.cy;

  function resizeCanvas(resetView = false) {
    const dpr = window.devicePixelRatio || 1;
    const rect = canvas.getBoundingClientRect();
    W = Math.max(300, Math.round(rect.width));
    H = Math.max(360, Math.round(rect.height));
    canvas.width = Math.round(W * dpr);
    canvas.height = Math.round(H * dpr);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    const ab = allBounds();
    const fullScale = Math.min((W * 0.86) / Math.max(2, ab.x1 - ab.x0), (H * 0.86) / Math.max(2, ab.y1 - ab.y0));
    cam.minScale = Math.max(0.2, fullScale * 0.65);
    cam.maxScale = Math.max(120, fullScale * 85);
    if (resetView) fitBounds(ab);
  }

  // ---- Filtering & search -------------------------------------------------------------------
  function recomputeMatches() {
    const tokens = state.q ? state.q.split(/\s+/).filter(Boolean) : [];
    const hasFilter = Boolean(state.area || state.sub || tokens.length);
    if (!hasFilter) {
      matchedMask = null;
      matchedCount = mods.length;
      statsEl.textContent = `${int(mods.length)} modules`;
      return;
    }
    const mask = new Uint8Array(mods.length);
    let cnt = 0;
    for (let i = 0; i < mods.length; i++) {
      const m = mods[i];
      if (state.area && m.area !== state.area) continue;
      if (state.sub && m.sub !== state.sub) continue;
      if (tokens.length && !tokens.every((t) => m.hay.includes(t))) continue;
      mask[i] = 1;
      cnt++;
    }
    matchedMask = mask;
    matchedCount = cnt;
    statsEl.textContent = `${int(cnt)} of ${int(mods.length)} modules`;
  }

  function fitMatched() {
    if (!matchedMask || matchedCount === 0) { fitBounds(allBounds()); return; }
    let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
    for (let i = 0; i < mods.length; i++) {
      if (!matchedMask[i]) continue;
      const m = mods[i];
      if (m.x < x0) x0 = m.x;
      if (m.x > x1) x1 = m.x;
      if (m.y < y0) y0 = m.y;
      if (m.y > y1) y1 = m.y;
    }
    fitBounds({ x0: x0 - 1.2, y0: y0 - 1.2, x1: x1 + 1.2, y1: y1 + 1.2 }, 0.78);
  }

  // ---- Rendering (60fps HTML5 canvas with semantic zoom LOD) --------------------------------
  function scheduleDraw() {
    if (rafPending) return;
    rafPending = true;
    requestAnimationFrame(() => { rafPending = false; draw(); });
  }

  function drawQuadArc(x0, y0, x1, y1) {
    const [ax, ay, bx, by] = (x0 < x1 || (x0 === x1 && y0 <= y1)) ? [x0, y0, x1, y1] : [x1, y1, x0, y0];
    const cx = (ax + bx) / 2 - (by - ay) * 0.16;
    const cy = (ay + by) / 2 + (bx - ax) * 0.16;
    ctx.beginPath();
    ctx.moveTo(x0, y0);
    ctx.quadraticCurveTo(cx, cy, x1, y1);
    ctx.stroke();
  }

  function draw() {
    if (!palette) refreshPalette();
    ctx.fillStyle = palette.bg;
    ctx.fillRect(0, 0, W, H);

    if (!mods.length) {
      ctx.fillStyle = palette.muted;
      ctx.font = "14px system-ui, sans-serif";
      ctx.textAlign = "center";
      ctx.fillText("No library modules to display.", W / 2, H / 2);
      return;
    }

    const ab = allBounds();
    const baseScale = Math.min((W * 0.86) / Math.max(2, ab.x1 - ab.x0), (H * 0.86) / Math.max(2, ab.y1 - ab.y0));
    const zoom = cam.scale / Math.max(0.01, baseScale);

    // 1. Sub-area province discs (culled to viewport).
    ctx.lineWidth = 1;
    for (let i = 0; i < subs.length; i++) {
      const s = subs[i];
      if (s.name === "(root)") continue;
      const px = sx(s.cx), py = sy(s.cy), pr = Math.max(5, s.r * cam.scale);
      if (px + pr < -20 || px - pr > W + 20 || py + pr < -20 || py - pr > H + 20) continue;
      const dim = (state.area && s.area !== state.area) || (state.sub && s.name !== state.sub);
      ctx.globalAlpha = dim ? 0.22 : 1;
      ctx.fillStyle = palette.subFill[i];
      ctx.strokeStyle = palette.subStroke[i];
      ctx.beginPath();
      ctx.arc(px, py, pr, 0, Math.PI * 2);
      ctx.fill();
      ctx.stroke();
    }
    ctx.globalAlpha = 1;

    // 2. Major cross-subarea import arcs (when toggled on).
    if (state.arcs && arcs.length) {
      const [ar, ag, abCol] = palette.arcBase;
      const arcCap = zoom > 2.2 ? arcs.length : Math.min(120, arcs.length);
      for (let i = 0; i < arcCap; i++) {
        const [a, b, cnt] = arcs[i];
        const sa = subs[a], sb = subs[b];
        if (!sa || !sb) continue;
        if (state.area && sa.area !== state.area && sb.area !== state.area) continue;
        if (state.sub && sa.name !== state.sub && sb.name !== state.sub) continue;
        const x0 = sx(sa.cx), y0 = sy(sa.cy), x1 = sx(sb.cx), y1 = sy(sb.cy);
        if ((x0 < -80 && x1 < -80) || (x0 > W + 80 && x1 > W + 80) ||
            (y0 < -80 && y1 < -80) || (y0 > H + 80 && y1 > H + 80)) continue;
        const f = Math.log1p(cnt) / maxArc;
        const alpha = (palette.dark ? 0.05 + 0.18 * f : 0.04 + 0.15 * f);
        ctx.strokeStyle = `rgba(${ar},${ag},${abCol},${alpha.toFixed(3)})`;
        ctx.lineWidth = 0.6 + 2.0 * f;
        drawQuadArc(x0, y0, x1, y1);
      }
    }

    // 3. Module dots (viewport-culled; active/matched modules stand out crisply).
    const dotUnit = Math.max(1.15, Math.min(5.2, 1.35 * Math.pow(zoom, 0.46)));
    const hasSearch = Boolean(state.q);
    const rings = [];
    for (let i = 0; i < mods.length; i++) {
      const m = mods[i];
      const px = sx(m.x), py = sy(m.y);
      if (px < -14 || px > W + 14 || py < -14 || py > H + 14) continue;
      const isMatch = !matchedMask || matchedMask[i] === 1;
      const r = dotUnit * m.baseR;
      ctx.globalAlpha = isMatch ? 0.92 : 0.10;
      ctx.fillStyle = modColor(m);
      ctx.beginPath();
      ctx.arc(px, py, r, 0, Math.PI * 2);
      ctx.fill();
      if (isMatch && hasSearch && matchedCount <= 450) {
        rings.push([px, py, r + 2.2, palette.focus, 1.4]);
      } else if (isMatch && state.color === "results" && m.resDecl > 0) {
        rings.push([px, py, r + 1.8, palette.ink, 1.1]);
      }
    }
    ctx.globalAlpha = 1;
    for (let i = 0; i < rings.length; i++) {
      const [px, py, rr, col, lw] = rings[i];
      ctx.strokeStyle = col;
      ctx.lineWidth = lw;
      ctx.beginPath();
      ctx.arc(px, py, rr, 0, Math.PI * 2);
      ctx.stroke();
    }

    // 4. Direct module import/importer arcs for the hovered or selected module.
    const focusIdx = state.hover != null ? state.hover : state.sel;
    if (focusIdx != null && mods[focusIdx]) {
      const fm = mods[focusIdx];
      const fx = sx(fm.x), fy = sy(fm.y);
      const deps = rawDeps[focusIdx] || [];
      const imrs = rawImrs[focusIdx] || [];
      ctx.lineWidth = 1.5;
      ctx.strokeStyle = palette.impCol;
      for (let k = 0; k < deps.length; k++) {
        const dm = mods[deps[k]];
        drawQuadArc(fx, fy, sx(dm.x), sy(dm.y));
      }
      ctx.strokeStyle = palette.imrCol;
      const imrCap = Math.min(18, imrs.length);
      for (let k = 0; k < imrCap; k++) {
        const im = mods[imrs[k]];
        drawQuadArc(sx(im.x), sy(im.y), fx, fy);
      }
      // Highlight focal module node.
      const fr = dotUnit * fm.baseR + 3.5;
      ctx.strokeStyle = palette.ink;
      ctx.lineWidth = 2.2;
      ctx.beginPath();
      ctx.arc(fx, fy, fr, 0, Math.PI * 2);
      ctx.stroke();
    }
    if (state.sel != null && state.sel !== focusIdx && mods[state.sel]) {
      const sm = mods[state.sel];
      ctx.strokeStyle = palette.focus;
      ctx.lineWidth = 2;
      ctx.beginPath();
      ctx.arc(sx(sm.x), sy(sm.y), dotUnit * sm.baseR + 3, 0, Math.PI * 2);
      ctx.stroke();
    }

    // 5. Collision-free cartographic labels with semantic zoom LOD:
    //    Country (area) labels at overview -> Province (sub-area) labels -> Module labels zoomed in.
    const placed = [];
    const fits = (x0, y0, x1, y1) => {
      if (x0 < 6 || x1 > W - 46 || y0 < 6 || y1 > H - 34) return false;
      for (let i = 0; i < placed.length; i++) {
        const p = placed[i];
        if (!(x1 < p[0] || x0 > p[2] || y1 < p[1] || y0 > p[3])) return false;
      }
      placed.push([x0, y0, x1, y1]);
      return true;
    };

    ctx.textAlign = "center";
    ctx.textBaseline = "middle";
    const halo = palette.bg;

    // Area (country) labels at low-to-medium zoom.
    if (zoom < 4.2) {
      const sortedAreas = areaGroups.filter((g) => g.count >= 10 && g.name !== "Other")
        .sort((a, b) => b.count - a.count);
      ctx.font = "700 12.5px system-ui, -apple-system, sans-serif";
      ctx.lineWidth = 3.5;
      ctx.lineJoin = "round";
      for (const ag of sortedAreas) {
        if (state.area && ag.name !== state.area) continue;
        const label = ag.name.toUpperCase().split("").join(" ");
        const lx = sx(ag.cx);
        const ly = sy(ag.topY) - 13;
        const tw = ctx.measureText(label).width;
        if (!fits(lx - tw / 2 - 4, ly - 8, lx + tw / 2 + 4, ly + 8)) continue;
        ctx.strokeStyle = halo;
        ctx.strokeText(label, lx, ly);
        ctx.fillStyle = palette.dark ? "rgba(245,244,240,0.68)" : "rgba(20,20,18,0.62)";
        ctx.fillText(label, lx, ly);
      }
    }

    // Sub-area (province) labels.
    if (zoom < 12) {
      const minMods = zoom < 1.3 ? 18 : zoom < 2.4 ? 7 : 2;
      const rankedSubs = subs.filter((s) => s.modules >= minMods && s.name !== "(root)")
        .sort((a, b) => b.modules - a.modules);
      ctx.lineJoin = "round";
      ctx.lineWidth = 3;
      for (const s of rankedSubs) {
        if (state.area && s.area !== state.area) continue;
        if (state.sub && s.name !== state.sub) continue;
        const lx = sx(s.cx), ly = sy(s.cy);
        const fs = Math.min(13.5, Math.max(10, 9.5 + Math.log2(Math.max(2, s.modules)) * 0.55));
        ctx.font = `600 ${fs.toFixed(1)}px system-ui, -apple-system, sans-serif`;
        const tw = ctx.measureText(s.short).width;
        if (!fits(lx - tw / 2 - 3, ly - fs / 2 - 2, lx + tw / 2 + 3, ly + fs / 2 + 2)) continue;
        ctx.strokeStyle = halo;
        ctx.strokeText(s.short, lx, ly);
        ctx.fillStyle = palette.ink;
        ctx.fillText(s.short, lx, ly);
      }
    }

    // Individual module labels when zoomed in (or when few search matches are highlighted).
    if (zoom >= 4.2 || (hasSearch && matchedCount > 0 && matchedCount <= 28)) {
      ctx.font = "500 10.5px system-ui, -apple-system, sans-serif";
      ctx.lineWidth = 2.6;
      // Label visible matched modules ordered by reach/size.
      const vis = [];
      for (let i = 0; i < mods.length; i++) {
        if (matchedMask && !matchedMask[i]) continue;
        const m = mods[i];
        const px = sx(m.x), py = sy(m.y);
        if (px >= 10 && px <= W - 10 && py >= 10 && py <= H - 10) vis.push([i, px, py]);
      }
      vis.sort((a, b) => (mods[b[0]].reach + mods[b[0]].code) - (mods[a[0]].reach + mods[a[0]].code));
      const cap = Math.min(80, vis.length);
      for (let k = 0; k < cap; k++) {
        const [i, px, py] = vis[k];
        const lbl = mods[i].leaf;
        const ly = py - dotUnit * mods[i].baseR - 7;
        const tw = ctx.measureText(lbl).width;
        if (!fits(px - tw / 2 - 2, ly - 6, px + tw / 2 + 2, ly + 6)) continue;
        ctx.strokeStyle = halo;
        ctx.strokeText(lbl, px, ly);
        ctx.fillStyle = palette.ink2;
        ctx.fillText(lbl, px, ly);
      }
    }
  }

  // ---- Hit testing & inspector card ---------------------------------------------------------
  function hitModule(px, py) {
    const ab = allBounds();
    const baseScale = Math.min((W * 0.86) / Math.max(2, ab.x1 - ab.x0), (H * 0.86) / Math.max(2, ab.y1 - ab.y0));
    const zoom = cam.scale / Math.max(0.01, baseScale);
    const dotUnit = Math.max(1.15, Math.min(5.2, 1.35 * Math.pow(zoom, 0.46)));
    let best = null, bestD = 10;
    // Prefer matched modules when a filter is active.
    for (let i = 0; i < mods.length; i++) {
      if (matchedMask && !matchedMask[i]) continue;
      const m = mods[i];
      const dx = sx(m.x) - px, dy = sy(m.y) - py;
      if (Math.abs(dx) > 18 || Math.abs(dy) > 18) continue;
      const d = Math.hypot(dx, dy) - dotUnit * m.baseR;
      if (d < bestD) { bestD = d; best = i; }
    }
    return best;
  }

  function renderInspector() {
    if (!inspector) return;
    if (state.sel == null || !mods[state.sel]) {
      const topSubs = subs.filter((s) => (!state.area || s.area === state.area) && s.name !== "(root)")
        .sort((a, b) => b.code - a.code || b.modules - a.modules).slice(0, 10);
      inspector.innerHTML =
        `<h3 style="margin:0 0 4px">${state.area ? `${key(state.area)}${esc(state.area)}` : "Explore the atlas"}</h3>` +
        `<p class="small" style="margin:0 0 10px">Click any module dot to inspect its metrics and hop along its imports, or pick a province below to zoom in.</p>` +
        `<div class="section-title">Largest provinces${state.area ? ` in ${esc(state.area)}` : ""} (by LOC)</div>` +
        `<div class="subarea-list">` +
        topSubs.map((s) => {
          const isAreaTop = s.name === s.area;
          const label = isAreaTop
            ? `${esc(s.area)} <span class="muted">(top-level)</span>`
            : state.area
              ? esc(s.short)
              : `${esc(s.short)} <span class="muted">${esc(s.area)}</span>`;
          const tip = `${s.name}: ${int(s.code)} LOC · ${int(s.modules)} modules`;
          return `<div class="subarea-row atlas-prov-row">` +
            `<a href="#sub=${encodeURIComponent(s.name)}" data-sub="${s.idx}" title="${esc(tip)}">${key(s.area)}${label}</a>` +
            `<span class="small muted num">${human(s.code)} · ${int(s.modules)}m</span></div>`;
        }).join("") + `</div>` +
        (state.area
          ? `<div class="area-footer"><a href="areas.html#area=${encodeURIComponent(state.area)}">Area card →</a>` +
            `<a href="modules.html#area=${encodeURIComponent(state.area)}">Modules →</a>` +
            `<a href="results.html#area=${encodeURIComponent(state.area)}">Results →</a></div>`
          : "");
      inspector.querySelectorAll("a[data-sub]").forEach((a) => {
        a.onclick = (ev) => {
          ev.preventDefault();
          const s = subs[+a.dataset.sub];
          if (!s) return;
          state.sub = s.name;
          state.area = s.area;
          fitBounds({ x0: s.cx - s.r * 1.15, y0: s.cy - s.r * 1.15, x1: s.cx + s.r * 1.15, y1: s.cy + s.r * 1.15 });
          syncUi();
          recomputeMatches();
          renderInspector();
          pushHash();
          scheduleDraw();
        };
      });
      return;
    }

    const m = mods[state.sel];
    const deps = rawDeps[m.idx] || [];
    const imrs = rawImrs[m.idx] || [];
    inspector.innerHTML =
      `<div style="display:flex;justify-content:space-between;align-items:center;gap:6px">` +
      `<span class="tag">${key(m.area)}${esc(m.sub)}</span>` +
      `<button type="button" class="bk-clear-btn" id="ins-close" aria-label="Clear selection">✕</button></div>` +
      `<h3 class="name" style="margin:5px 0 6px">${esc(m.name)}</h3>` +
      `<div class="links" style="margin:0 0 10px">` +
      `<a href="modules.html#m=${encodeURIComponent(m.name)}"><b>Module view →</b></a>` +
      `<a href="${esc(V.apiModule(m.name))}">API docs</a>` +
      `<a href="${esc(V.source(V.modPath(m.name) + ".lean"))}">Source</a>` +
      `</div>` +
      `<div class="stats" style="grid-template-columns:repeat(2,minmax(0,1fr));gap:8px">` +
      `<div class="stat"><div class="v num">${human(m.code)}</div><div class="l">lines of code</div></div>` +
      `<div class="stat"><div class="v num">${int(m.theorems)}</div><div class="l">theorems</div></div>` +
      `<div class="stat"><div class="v num">${int(m.reach)}</div><div class="l">rebuilds</div></div>` +
      `<div class="stat"><div class="v num">${int(m.depth)}</div><div class="l">import depth</div></div>` +
      `<div class="stat"><div class="v num">${int(m.commits)}</div><div class="l">commits</div></div>` +
      `<div class="stat"><div class="v num">${int(m.resRest)}</div><div class="l">${m.resDecl ? `results (${m.resDecl} stated)` : "results resting"}</div></div>` +
      `</div>` +
      `<div class="section-title">Top imports (cyan · ${int(m.imports)} total)</div>` +
      (deps.length
        ? `<div class="namelist" style="flex-direction:column">${deps.map((d) =>
            `<a href="#m=${encodeURIComponent(mods[d].name)}" data-sel="${d}">${key(mods[d].area)}${esc(mods[d].name)}</a>`
          ).join("")}</div>`
        : m.imports > 0
          ? `<p class="empty">Only omitted base imports (e.g. <code>Init</code>) — <a href="modules.html#m=${encodeURIComponent(m.name)}">open module view</a>.</p>`
          : `<p class="empty">None.</p>`) +
      `<div class="section-title">Sample importers (amber · ${int(m.importers)} total)</div>` +
      (imrs.length
        ? `<div class="namelist" style="flex-direction:column">${imrs.slice(0, 6).map((d) =>
            `<a href="#m=${encodeURIComponent(mods[d].name)}" data-sel="${d}">${key(mods[d].area)}${esc(mods[d].name)}</a>`
          ).join("")}</div>`
        : m.importers > 0
          ? `<p class="empty">Not in top-6 preview edges — <a href="modules.html#m=${encodeURIComponent(m.name)}">open module view</a> for all ${int(m.importers)}.</p>`
          : `<p class="empty">None.</p>`);

    document.getElementById("ins-close").onclick = () => {
      state.sel = null;
      renderInspector();
      pushHash();
      scheduleDraw();
    };
    inspector.querySelectorAll("a[data-sel]").forEach((a) => {
      a.onclick = (ev) => {
        ev.preventDefault();
        selectMod(+a.dataset.sel, true, true);
      };
    });
  }

  function selectMod(idx, center = false, updateUrl = true) {
    state.sel = idx;
    if (center && idx != null && mods[idx]) {
      const m = mods[idx];
      cam.cx = m.x;
      cam.cy = m.y;
      const targetMin = Math.min(cam.maxScale, cam.minScale * 7.5);
      if (cam.scale < targetMin) cam.scale = targetMin;
    }
    renderInspector();
    if (updateUrl) pushHash();
    scheduleDraw();
  }

  // ---- Pan, scroll-zoom, pinch-zoom & keyboard controls ------------------------------------
  function zoomAt(px, py, factor) {
    const bx = wxOf(px), by = wyOf(py);
    cam.scale = Math.max(cam.minScale, Math.min(cam.maxScale, cam.scale * factor));
    cam.cx = bx - (px - W / 2) / cam.scale;
    cam.cy = by - (H / 2 - py) / cam.scale;
    scheduleDraw();
  }

  let drag = null;
  canvas.addEventListener("mousedown", (ev) => {
    if (ev.button !== 0) return;
    drag = { x: ev.clientX, y: ev.clientY, cx: cam.cx, cy: cam.cy, moved: false };
  });
  window.addEventListener("mousemove", (ev) => {
    if (!drag) return;
    const dx = ev.clientX - drag.x, dy = ev.clientY - drag.y;
    if (Math.hypot(dx, dy) > 3) drag.moved = true;
    if (drag.moved) {
      V.hideTip();
      cam.cx = drag.cx - dx / cam.scale;
      cam.cy = drag.cy + dy / cam.scale;
      scheduleDraw();
    }
  });
  window.addEventListener("mouseup", (ev) => {
    if (!drag) return;
    const wasMoved = drag.moved;
    drag = null;
    if (!wasMoved && ev.target === canvas) {
      const r = canvas.getBoundingClientRect();
      const hit = hitModule(ev.clientX - r.left, ev.clientY - r.top);
      selectMod(hit, false, true);
    }
  });

  canvas.addEventListener("mousemove", (ev) => {
    if (drag && drag.moved) return;
    const r = canvas.getBoundingClientRect();
    const hit = hitModule(ev.clientX - r.left, ev.clientY - r.top);
    if (hit !== state.hover) {
      state.hover = hit;
      canvas.style.cursor = hit != null ? "pointer" : "grab";
      scheduleDraw();
    }
    if (hit == null) {
      V.hideTip();
      return;
    }
    const m = mods[hit];
    const resLine = m.resDecl
      ? `<div class="row"><span>Results stated</span><span><b>${int(m.resDecl)}</b> (${int(m.resRest)} resting)</span></div>`
      : m.resRest
        ? `<div class="row"><span>Results resting</span><span>${int(m.resRest)}</span></div>`
        : "";
    V.showTip(
      `<div class="t">${esc(m.name)}</div>` +
      `<div class="small" style="margin-bottom:3px">${key(m.area)}${esc(m.sub)}</div>` +
      `<div class="row"><span>Code / Theorems</span><span>${int(m.code)} LOC · ${int(m.theorems)}</span></div>` +
      `<div class="row"><span>Rebuilds / Depth</span><span>${int(m.reach)} · depth ${int(m.depth)}</span></div>` +
      `<div class="row"><span>Commits</span><span>${int(m.commits)}</span></div>` +
      resLine +
      `<div class="tip-sub">Click to inspect · double-click to zoom in</div>`,
      ev.clientX, ev.clientY,
    );
  });
  canvas.addEventListener("mouseleave", () => {
    if (state.hover != null) { state.hover = null; scheduleDraw(); }
    V.hideTip();
  });
  canvas.addEventListener("dblclick", (ev) => {
    const r = canvas.getBoundingClientRect();
    zoomAt(ev.clientX - r.left, ev.clientY - r.top, 2.2);
  });
  canvas.addEventListener("wheel", (ev) => {
    ev.preventDefault();
    const r = canvas.getBoundingClientRect();
    const delta = Math.max(-180, Math.min(180, ev.deltaY));
    zoomAt(ev.clientX - r.left, ev.clientY - r.top, Math.exp(-delta * 0.0022));
  }, { passive: false });

  // Touch pan & two-finger pinch-zoom.
  let touchState = null;
  canvas.addEventListener("touchstart", (ev) => {
    if (ev.touches.length === 1) {
      const t = ev.touches[0];
      touchState = { mode: "pan", x: t.clientX, y: t.clientY, cx: cam.cx, cy: cam.cy, moved: false };
    } else if (ev.touches.length === 2) {
      const [a, b] = ev.touches;
      touchState = {
        mode: "pinch",
        dist: Math.max(10, Math.hypot(b.clientX - a.clientX, b.clientY - a.clientY)),
        scale: cam.scale,
        mx: (a.clientX + b.clientX) / 2,
        my: (a.clientY + b.clientY) / 2,
      };
    }
  }, { passive: true });
  canvas.addEventListener("touchmove", (ev) => {
    if (!touchState) return;
    ev.preventDefault();
    if (touchState.mode === "pan" && ev.touches.length === 1) {
      const t = ev.touches[0];
      const dx = t.clientX - touchState.x, dy = t.clientY - touchState.y;
      if (Math.hypot(dx, dy) > 4) touchState.moved = true;
      cam.cx = touchState.cx - dx / cam.scale;
      cam.cy = touchState.cy + dy / cam.scale;
      scheduleDraw();
    } else if (touchState.mode === "pinch" && ev.touches.length === 2) {
      const [a, b] = ev.touches;
      const d = Math.max(10, Math.hypot(b.clientX - a.clientX, b.clientY - a.clientY));
      const r = canvas.getBoundingClientRect();
      const target = touchState.scale * (d / touchState.dist);
      zoomAt(touchState.mx - r.left, touchState.my - r.top, target / cam.scale);
    }
  }, { passive: false });
  canvas.addEventListener("touchend", (ev) => {
    if (touchState && touchState.mode === "pan" && !touchState.moved && ev.changedTouches.length === 1) {
      const t = ev.changedTouches[0];
      const r = canvas.getBoundingClientRect();
      selectMod(hitModule(t.clientX - r.left, t.clientY - r.top), false, true);
    }
    if (ev.touches.length === 0) touchState = null;
  });

  canvas.addEventListener("keydown", (ev) => {
    if (ev.key === "+" || ev.key === "=") { ev.preventDefault(); zoomAt(W / 2, H / 2, 1.5); }
    else if (ev.key === "-" || ev.key === "_") { ev.preventDefault(); zoomAt(W / 2, H / 2, 1 / 1.5); }
    else if (ev.key === "0") { ev.preventDefault(); fitBounds(allBounds()); scheduleDraw(); }
    else if (ev.key === "Escape") { state.sel = null; renderInspector(); pushHash(); scheduleDraw(); }
  });

  document.getElementById("zoom-in").onclick = () => zoomAt(W / 2, H / 2, 1.6);
  document.getElementById("zoom-out").onclick = () => zoomAt(W / 2, H / 2, 1 / 1.6);
  const resetAll = () => {
    state.area = ""; state.sub = ""; state.q = ""; state.qRaw = ""; qEl.value = "";
    fitBounds(allBounds());
    syncUi(); recomputeMatches(); renderInspector(); pushHash(); scheduleDraw();
  };
  document.getElementById("zoom-reset").onclick = () => { fitBounds(allBounds()); scheduleDraw(); };
  fitBtn.onclick = resetAll;

  // ---- Toolbar bindings & URL hash persistence ----------------------------------------------
  function syncUi() {
    qEl.value = state.qRaw;
    colorSel.value = state.color;
    arcsBtn.setAttribute("aria-pressed", String(state.arcs));
    areaChips.querySelectorAll("button[data-area]").forEach((b) => {
      b.setAttribute("aria-pressed", String(b.dataset.area === state.area));
    });
    updateScaleLegend();
  }

  function pushHash() {
    V.setHash({
      m: state.sel != null && mods[state.sel] ? mods[state.sel].name : "",
      area: state.area,
      sub: state.sub,
      color: state.color === "area" ? "" : state.color,
      arcs: state.arcs ? "" : "0",
      q: state.qRaw,
    });
  }

  qEl.oninput = () => {
    state.qRaw = qEl.value.trim();
    state.q = state.qRaw.toLowerCase();
    recomputeMatches();
    pushHash();
    scheduleDraw();
  };
  qEl.onkeydown = (ev) => {
    if (ev.key === "Enter" && state.q && matchedCount > 0) {
      if (matchedCount === 1) {
        const idx = matchedMask.indexOf(1);
        if (idx >= 0) selectMod(idx, true, true);
      } else {
        fitMatched();
        scheduleDraw();
      }
    }
  };
  colorSel.onchange = () => {
    state.color = colorSel.value;
    updateScaleLegend();
    pushHash();
    scheduleDraw();
  };
  arcsBtn.onclick = () => {
    state.arcs = !state.arcs;
    arcsBtn.setAttribute("aria-pressed", String(state.arcs));
    pushHash();
    scheduleDraw();
  };

  function applyHash(initial = false) {
    const h = V.getHash();
    state.qRaw = (h.q || "").trim();
    state.q = state.qRaw.toLowerCase();
    state.color = h.color && COLOR_BY_KEY[h.color] ? h.color : "area";
    state.arcs = h.arcs !== "0";
    state.sub = h.sub && subs.some((s) => s.name === h.sub) ? h.sub : "";
    state.area = h.area && AREAS.includes(h.area)
      ? h.area
      : (state.sub ? (subs.find((s) => s.name === state.sub) || {}).area || "" : "");
    syncUi();
    recomputeMatches();

    if (h.m && byModName.has(h.m)) {
      selectMod(byModName.get(h.m), true, false);
      return;
    }
    state.sel = null;
    if (state.sub) {
      const s = subs.find((x) => x.name === state.sub);
      if (s) fitBounds({ x0: s.cx - s.r * 1.15, y0: s.cy - s.r * 1.15, x1: s.cx + s.r * 1.15, y1: s.cy + s.r * 1.15 });
    } else if (state.area) {
      const ag = areaGroups.find((g) => g.name === state.area);
      if (ag && ag.count) fitBounds({ x0: ag.lo[0], y0: ag.lo[1], x1: ag.hi[0], y1: ag.hi[1] });
    } else if (state.q && matchedCount > 0) {
      fitMatched();
    } else if (initial) {
      fitBounds(allBounds());
    }
    renderInspector();
    scheduleDraw();
  }

  document.addEventListener("themechange", () => { refreshPalette(); scheduleDraw(); });
  window.matchMedia("(prefers-color-scheme: dark)").addEventListener("change", () => {
    refreshPalette();
    scheduleDraw();
  });
  let rt;
  window.addEventListener("resize", () => {
    clearTimeout(rt);
    rt = setTimeout(() => { resizeCanvas(false); scheduleDraw(); }, 100);
  });
  window.addEventListener("hashchange", () => applyHash(false));

  window.__csfCiteContext = () => {
    if (state.sel == null || !mods[state.sel]) return null;
    const m = mods[state.sel];
    const fullMod = meta.libRoot ? `${meta.libRoot}.${m.name}` : m.name;
    const src = V.source(V.modPath(m.name) + ".lean");
    return {
      label: "This module",
      title: fullMod,
      keySuffix: fullMod,
      hash: "m=" + encodeURIComponent(m.name),
      sourceUrl: src && /^https?:\/\//i.test(src) ? src : "",
    };
  };

  refreshPalette();
  resizeCanvas(true);
  applyHash(true);
})();
