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
    "desc-fo": "#2a78d6",
    "desc-tc": "#1baf7a",
    "desc-fp": "#00838f",
    "desc-so": "#6250d6",
    "desc-high": "#c93838",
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
    const pinned = has(TABS, state.tab) && TABS[state.tab].large ? inspPin[state.tab] || "" : "";
    if (state.tab && state.tab !== "uniform") pairs.push(["tab", state.tab]);
    else if (state.cell || state.cls || pinned || state.filter !== "all" || state.q) {
      pairs.push(["tab", state.tab]);
    }
    if (state.cell) {
      // Keep the inspected class too, so a link reopens the same two lists.
      if (pinned) pairs.push(["cls", pinned]);
      pairs.push(["cell", state.cell]);
    } else if (state.cls) pairs.push(["cls", state.cls]);
    else if (pinned) pairs.push(["insp", pinned]); // inspector open, drawer closed
    if (state.filter && state.filter !== "all") pairs.push(["filter", state.filter]);
    if (state.q) pairs.push(["q", state.q]);
    const qs = pairs.map(([k, v]) => `${encodeURIComponent(k)}=${encodeURIComponent(v)}`).join("&");
    history.replaceState(null, "", qs ? "#" + qs : location.pathname + location.search);
  }

  // ---- Hasse diagram layout & SVG rendering -----------------------------------------------
  const hasseIndex = {};

  // Isotonic (pool-adjacent-violators) placement: positions closest in least squares to `desired`
  // that keep the given left-to-right order with at least `sep[i]` between items i and i + 1.
  function placeRow(desired, sep) {
    const n = desired.length;
    const offs = [0];
    for (let i = 1; i < n; i++) offs.push(offs[i - 1] + sep[i - 1]);
    const blocks = [];
    for (let i = 0; i < n; i++) {
      blocks.push({ sum: desired[i] - offs[i], cnt: 1 });
      while (blocks.length > 1) {
        const b = blocks[blocks.length - 1], a = blocks[blocks.length - 2];
        if (a.sum / a.cnt <= b.sum / b.cnt) break;
        a.sum += b.sum; a.cnt += b.cnt; blocks.pop();
      }
    }
    const out = [];
    blocks.forEach((b) => { for (let k = 0; k < b.cnt; k++) out.push(b.sum / b.cnt + offs[out.length]); });
    return out;
  }

  function renderHasse(tab) {
    const host = document.getElementById(`hasse-${tab.id}`);
    const famHost = document.getElementById(`fam-${tab.id}`);
    if (!host) return;
    const { clusters, edges, separations } = tab.hasse;
    const maxRank = Math.max(0, ...clusters.map((c) => c.rank));
    const hasBadges = clusters.some((c) => c.badge);
    const nodeH = hasBadges ? 38 : 26;
    const rowGap = hasBadges ? 70 : (maxRank >= 10 ? 64 : 56);
    const padY = 28;
    const H = maxRank * rowGap + padY * 2;

    // Layered graph: every cover edge spanning several layers is split by one dummy point per
    // intermediate layer, so long edges are ordered and spaced like nodes and never cross boxes.
    const items = {};
    const layers = Array.from({ length: maxRank + 1 }, () => []);
    clusters.forEach((c) => {
      const label = c.members.join(" = ");
      const w = Math.max(62, Math.max(label.length, (c.badge || "").length + 2) * 7.4 + 22);
      items[c.id] = { id: c.id, rank: c.rank, w, h: nodeH, dummy: false, cluster: c, label };
      layers[c.rank].push(c.id);
    });
    const lowerNbrs = {}, upperNbrs = {};
    Object.keys(items).forEach((id) => { lowerNbrs[id] = []; upperNbrs[id] = []; });
    const link = (lo, hi) => { upperNbrs[lo].push(hi); lowerNbrs[hi].push(lo); };
    const chains = edges.map((e, k) => {
      const chain = [e.from];
      for (let r = items[e.from].rank + 1; r < items[e.to].rank; r++) {
        const id = `\u0000${k}:${r}`;
        items[id] = { id, rank: r, w: 0, h: 0, dummy: true };
        lowerNbrs[id] = []; upperNbrs[id] = [];
        layers[r].push(id);
        chain.push(id);
      }
      chain.push(e.to);
      for (let i = 0; i + 1 < chain.length; i++) link(chain[i], chain[i + 1]);
      return chain;
    });

    // Crossing reduction: barycenter sweeps, keeping the ordering with fewest crossings.
    const pos = {};
    const index = () => layers.forEach((row) => row.forEach((id, i) => { pos[id] = i; }));
    index();
    const crossings = () => {
      let total = 0;
      for (let r = 0; r < maxRank; r++) {
        const segs = [];
        layers[r].forEach((id) => upperNbrs[id].forEach((v) => segs.push([pos[id], pos[v]])));
        for (let i = 0; i < segs.length; i++) {
          for (let j = i + 1; j < segs.length; j++) {
            if ((segs[i][0] - segs[j][0]) * (segs[i][1] - segs[j][1]) < 0) total++;
          }
        }
      }
      return total;
    };
    const baryKey = (id, nbrs) => (nbrs[id].length
      ? nbrs[id].reduce((s, v) => s + pos[v], 0) / nbrs[id].length : pos[id]);
    let best = layers.map((row) => row.slice());
    let bestCross = crossings();
    for (let iter = 0; iter < 12 && bestCross > 0; iter++) {
      const downward = iter % 2 === 1;
      const sweep = downward
        ? Array.from({ length: maxRank }, (_, k) => maxRank - 1 - k)
        : Array.from({ length: maxRank }, (_, k) => k + 1);
      sweep.forEach((r) => {
        const nbrs = downward ? upperNbrs : lowerNbrs;
        const keyed = layers[r].map((id) => [baryKey(id, nbrs), pos[id], id]);
        keyed.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
        layers[r] = keyed.map((k) => k[2]);
        layers[r].forEach((id, i) => { pos[id] = i; });
      });
      const c = crossings();
      if (c < bestCross) { bestCross = c; best = layers.map((row) => row.slice()); }
    }
    best.forEach((row, r) => { layers[r] = row; });
    index();
    // Local refinement: swap adjacent items while that removes crossings.
    for (let pass = 0; pass < 4 && bestCross > 0; pass++) {
      let improved = false;
      layers.forEach((row) => {
        for (let i = 0; i + 1 < row.length; i++) {
          [row[i], row[i + 1]] = [row[i + 1], row[i]];
          index();
          const c = crossings();
          if (c < bestCross) { bestCross = c; improved = true; } else {
            [row[i], row[i + 1]] = [row[i + 1], row[i]];
            index();
          }
        }
      });
      if (!improved) break;
    }
    // Complement pairs sharing a layer read in grid order (NP before coNP, Σ before Π).
    const gridOrder = {};
    tab.nodes.forEach((n, i) => { gridOrder[n] = i; });
    const clusterOf = {};
    clusters.forEach((c) => c.members.forEach((m) => { clusterOf[m] = c.id; }));
    clusters.forEach((c) => c.members.forEach((m) => {
      const partner = clusterOf[(tab.classes[m] || {}).complement];
      if (!partner || partner === c.id || items[partner].rank !== c.rank) return;
      const [first, second] = gridOrder[c.id] < gridOrder[partner] ? [c.id, partner] : [partner, c.id];
      if (pos[first] > pos[second]) {
        const row = layers[c.rank];
        row[pos[first]] = second; row[pos[second]] = first;
        index();
      }
    }));

    // Coordinates: pack each layer, then relax toward neighbour averages while keeping order and
    // spacing (real boxes 22px apart, dummy lanes 12px from anything).
    const gapOf = (a, b) => (items[a].dummy || items[b].dummy ? 14 : 30) + (items[a].w + items[b].w) / 2;
    const xs = {};
    layers.forEach((row) => {
      let x = 0;
      row.forEach((id, i) => { if (i) x += gapOf(row[i - 1], id); xs[id] = x; });
      const mid = x / 2;
      row.forEach((id) => { xs[id] -= mid; });
    });
    for (let iter = 0; iter < 16; iter++) {
      const downward = iter % 2 === 1;
      const sweep = downward
        ? Array.from({ length: maxRank + 1 }, (_, k) => maxRank - k)
        : Array.from({ length: maxRank + 1 }, (_, k) => k);
      sweep.forEach((r) => {
        const row = layers[r];
        if (!row.length) return;
        const desired = row.map((id) => {
          const nb = [...lowerNbrs[id], ...upperNbrs[id]];
          if (!nb.length) return xs[id];
          // Dummies pull harder so long edges run straight.
          const weight = (v) => (items[v].dummy ? 2 : 1);
          let sw = 0, sx = 0;
          nb.forEach((v) => { sw += weight(v); sx += weight(v) * xs[v]; });
          return items[id].dummy ? sx / sw : 0.5 * xs[id] + 0.5 * (sx / sw);
        });
        const sep = row.slice(1).map((id, i) => gapOf(row[i], id));
        placeRow(desired, sep).forEach((x, i) => { xs[row[i]] = x; });
      });
    }

    const laneStep = 14;
    const marginGap = 20;
    const nonDirectSeps = separations.filter(
      (sp) => !edges.some((e) => e.from === sp.low && e.to === sp.high)
    );
    const minX = Math.min(...Object.keys(items).map((id) => xs[id] - items[id].w / 2));
    const padX = 40;
    let W = 0;
    const coords = {};
    const memberToCluster = {};
    Object.values(items).forEach((it) => {
      const x = xs[it.id] - minX + padX;
      const y = H - padY - it.rank * rowGap; // bottom = smallest rank, top = largest rank
      W = Math.max(W, x + it.w / 2 + padX);
      if (it.dummy) { coords[it.id] = { x, y, w: 0, h: 0, dummy: true }; return; }
      const row = layers[it.rank];
      coords[it.id] = {
        x, y, w: it.w, h: it.h, label: it.label, badge: it.cluster.badge || "", cluster: it.cluster,
        rowIdx: row.indexOf(it.id), rowLen: row.length,
      };
      it.cluster.members.forEach((m) => { memberToCluster[m] = it.id; });
    });
    if (W < 560) {
      // Centre narrow diagrams in the minimum canvas width.
      const shift = (560 - W) / 2;
      Object.values(coords).forEach((p) => { p.x += shift; });
      W = 560;
    }

    // Assign non-adjacent separation paths to distinct left/right outer margin lanes
    // strictly outside all node boxes so no segment crosses unrelated nodes.
    const leftSeps = [];
    const rightSeps = [];
    nonDirectSeps.forEach((sp) => {
      const a = coords[sp.low], b = coords[sp.high];
      if (!a || !b) return;
      const leftBlocked = a.rowIdx + b.rowIdx;
      const rightBlocked = (a.rowLen - 1 - a.rowIdx) + (b.rowLen - 1 - b.rowIdx);
      const useLeft = leftBlocked < rightBlocked || (leftBlocked === rightBlocked && a.x + b.x < W);
      (useLeft ? leftSeps : rightSeps).push({ sp, a, b, useLeft });
    });
    const bySpan = (u, v) => Math.abs(u.a.y - u.b.y) - Math.abs(v.a.y - v.b.y);
    leftSeps.sort(bySpan);
    rightSeps.sort(bySpan);

    const nodeVals = Object.values(coords);
    let minNodeLeft = nodeVals.length ? Math.min(...nodeVals.map((p) => p.x - p.w / 2)) : padX;
    let maxNodeRight = nodeVals.length ? Math.max(...nodeVals.map((p) => p.x + p.w / 2)) : W - padX;
    const needLeft = leftSeps.length ? marginGap + (leftSeps.length - 1) * laneStep + 14 : 14;
    const needRight = rightSeps.length ? marginGap + (rightSeps.length - 1) * laneStep + 14 : 14;
    if (minNodeLeft < needLeft) {
      const shift = needLeft - minNodeLeft;
      nodeVals.forEach((p) => { p.x += shift; });
      minNodeLeft += shift;
      maxNodeRight += shift;
      W += shift;
    }
    if (maxNodeRight + needRight > W) {
      W = maxNodeRight + needRight;
    }

    function roundedPath(pts, maxR) {
      const f = (n) => n.toFixed(1);
      let out = `M${f(pts[0][0])},${f(pts[0][1])}`;
      for (let i = 1; i < pts.length - 1; i++) {
        const [x0, y0] = pts[i - 1], [x1, y1] = pts[i], [x2, y2] = pts[i + 1];
        const dx1 = x1 - x0, dy1 = y1 - y0, len1 = Math.hypot(dx1, dy1);
        const dx2 = x2 - x1, dy2 = y2 - y1, len2 = Math.hypot(dx2, dy2);
        const r = Math.min(maxR, len1 / 2, len2 / 2);
        if (r < 0.5) {
          out += ` L${f(x1)},${f(y1)}`;
        } else {
          out += ` L${f(x1 - (dx1 / len1) * r)},${f(y1 - (dy1 / len1) * r)}` +
            ` Q${f(x1)},${f(y1)} ${f(x1 + (dx2 / len2) * r)},${f(y1 + (dy2 / len2) * r)}`;
        }
      }
      const last = pts[pts.length - 1];
      return out + ` L${f(last[0])},${f(last[1])}`;
    }

    // Never shrink below 80% scale: wide diagrams scroll horizontally instead of turning illegible.
    let svg = `<svg viewBox="0 0 ${W.toFixed(1)} ${H}" style="max-width:${Math.ceil(W)}px;` +
      `min-width:${Math.ceil(Math.min(W, Math.max(560, W * 0.8)))}px" xmlns="http://www.w3.org/2000/svg">`;
    svg += `<defs>
      <marker id="arr-solid-${tab.id}" viewBox="0 0 10 8" refX="9" refY="4" markerWidth="6" markerHeight="5" orient="auto">
        <path d="M0,0 L10,4 L0,8 z" fill="#1b8a5a"/></marker>
      <marker id="arr-dash-${tab.id}" viewBox="0 0 10 8" refX="9" refY="4" markerWidth="6" markerHeight="5" orient="auto">
        <path d="M0,0 L10,4 L0,8 z" fill="#c27d0e"/></marker>
      <marker id="arr-sep-${tab.id}" viewBox="0 0 10 8" refX="9" refY="4" markerWidth="6" markerHeight="5" orient="auto">
        <path d="M0,0 L10,4 L0,8 z" fill="#c93838"/></marker>
    </defs>`;

    // Minimal proved strict separation paths routed orthogonally through the outer margins.
    const allRouted = [
      ...leftSeps.map((it, idx) => ({ ...it, laneX: minNodeLeft - marginGap - idx * laneStep })),
      ...rightSeps.map((it, idx) => ({ ...it, laneX: maxNodeRight + marginGap + idx * laneStep })),
    ];
    const sideKey = (id, left) => `${id}:${left ? "L" : "R"}`;
    const enteredSide = new Set(allRouted.map((it) => sideKey(it.sp.high, it.useLeft)));
    const exitedSide = new Set(allRouted.map((it) => sideKey(it.sp.low, it.useLeft)));
    const cornerR = Math.min(10, Math.max(4, (rowGap - nodeH) / 2 - 2));
    allRouted.forEach(({ sp, a, b, useLeft, laneX }) => {
      const dir = useLeft ? -1 : 1;
      const aBlocked = useLeft ? a.rowIdx > 0 : a.rowIdx < a.rowLen - 1;
      const bBlocked = useLeft ? b.rowIdx > 0 : b.rowIdx < b.rowLen - 1;
      const pts = [];
      if (!aBlocked) {
        const ya = enteredSide.has(sideKey(sp.low, useLeft)) ? a.y - 4 : a.y;
        pts.push([a.x + dir * (a.w / 2), ya], [laneX, ya]);
      } else {
        const sx = a.x + dir * Math.min(10, a.w / 4);
        const ya = a.y - rowGap / 2;
        pts.push([sx, a.y - a.h / 2], [sx, ya], [laneX, ya]);
      }
      if (!bBlocked) {
        const yb = exitedSide.has(sideKey(sp.high, useLeft)) ? b.y + 4 : b.y;
        pts.push([laneX, yb], [b.x + dir * (b.w / 2), yb]);
      } else {
        const tx = b.x + dir * Math.min(10, b.w / 4);
        const yb = b.y + rowGap / 2;
        pts.push([laneX, yb], [tx, yb], [tx, b.y + b.h / 2]);
      }
      const d = roundedPath(pts, cornerR);
      svg += `<path class="h-edge h-sep" data-from="${esc(sp.high)}" data-to="${esc(sp.low)}" ` +
        `data-u="${esc(sp.low)}" data-v="${esc(sp.high)}" d="${d}" fill="none" ` +
        `stroke="#c93838" stroke-width="1.6" stroke-dasharray="3,3" opacity="0.78" ` +
        `marker-end="url(#arr-sep-${tab.id})">` +
        `<title>${esc(sp.low)} ⊊ ${esc(sp.high)} (proved strict separation — click for proof)</title></path>`;
    });

    // Cover edges. Attachment points are spread along box edges (ordered by where the edge goes),
    // and each dummy point becomes a straight vertical run through its layer's band, so curves
    // only bend in the gaps between layers and never clip a neighbouring box.
    const attachX = {};
    const spread = (id, ends) => {
      const p = coords[id];
      ends.sort((u, v) => u.toward - v.toward || u.k - v.k);
      const n = ends.length;
      const span = Math.min(p.w * 0.6, (n - 1) * 12);
      ends.forEach((end, i) => {
        attachX[`${end.k}:${end.side}`] = p.x + (n > 1 ? (i / (n - 1) - 0.5) * span : 0);
      });
    };
    const outs = {}, ins = {};
    edges.forEach((e, k) => {
      const ch = chains[k];
      (outs[e.from] = outs[e.from] || []).push({ k, side: "from", toward: coords[ch[1]].x });
      (ins[e.to] = ins[e.to] || []).push({ k, side: "to", toward: coords[ch[ch.length - 2]].x });
    });
    Object.entries(outs).forEach(([id, ends]) => spread(id, ends));
    Object.entries(ins).forEach(([id, ends]) => spread(id, ends));
    // Each dummy point owns a corridor through its layer's band: up to the neighbouring boxes,
    // and halfway (minus a margin) to neighbouring dummies, so edges keep their crossing-reduced
    // order. The edge is then pulled taut through those corridors (the shortest path), which
    // gives straight lines that bend only where a box is in the way.
    const corridor = (id) => {
      const it = items[id], row = layers[it.rank], i = row.indexOf(id), x = coords[id].x;
      const bound = (j, side) => {
        if (j < 0 || j >= row.length) return side < 0 ? 6 : W - 6;
        const q = coords[row[j]];
        if (q.dummy) return (x + q.x) / 2 - side * 2;
        return q.x + side * (-q.w / 2 - 11);
      };
      const lo = bound(i - 1, -1), hi = bound(i + 1, 1);
      return lo <= hi ? [lo, hi] : [x, x];
    };
    const tautPath = (pts, ranges) => {
      // Gauss-Seidel on the convex path length: each free point moves to the straight line
      // through its neighbours, clamped to its corridor. Converges to the taut string.
      for (let iter = 0; iter < 300; iter++) {
        let moved = 0;
        for (let i = 1; i + 1 < pts.length; i++) {
          const [x0, y0] = pts[i - 1], [x2, y2] = pts[i + 1], y = pts[i][1];
          const t = (y - y0) / (y2 - y0);
          const x = Math.min(ranges[i][1], Math.max(ranges[i][0], x0 + t * (x2 - x0)));
          moved = Math.max(moved, Math.abs(x - pts[i][0]));
          pts[i][0] = x;
        }
        if (moved < 0.01) break;
      }
      // Keep only the real bends.
      const out = [pts[0]];
      for (let i = 1; i + 1 < pts.length; i++) {
        const [x0, y0] = out[out.length - 1], [x2, y2] = pts[i + 1], [x, y] = pts[i];
        if (Math.abs(x0 + ((y - y0) / (y2 - y0)) * (x2 - x0) - x) > 0.6) out.push(pts[i]);
      }
      out.push(pts[pts.length - 1]);
      return out;
    };
    edges.forEach((e, k) => {
      const chain = chains[k].map((id) => coords[id]);
      if (chain.some((p) => !p)) return;
      const pts = [[attachX[`${k}:from`], chain[0].y - chain[0].h / 2]];
      const ranges = [null];
      chains[k].slice(1, -1).forEach((id) => {
        const p = coords[id], r = corridor(id);
        pts.push([p.x, p.y + nodeH / 2 + 5], [p.x, p.y - nodeH / 2 - 5]);
        ranges.push(r, r);
      });
      const last = chain[chain.length - 1];
      pts.push([attachX[`${k}:to`], last.y + last.h / 2]);
      ranges.push(null);
      const d = roundedPath(tautPath(pts, ranges), 18);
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
        `width="${p.w.toFixed(1)}" height="${p.h}" rx="7" fill="var(--body-bg)"/>` +
        `<rect x="${(p.x - p.w / 2).toFixed(1)}" y="${(p.y - p.h / 2).toFixed(1)}" ` +
        `width="${p.w.toFixed(1)}" height="${p.h}" rx="7" fill="${col}" fill-opacity="0.16" ` +
        `stroke="${col}" stroke-width="1.6"${eqDash}/>` +
        (p.badge
          ? `<text x="${p.x.toFixed(1)}" y="${(p.y - 2).toFixed(1)}" text-anchor="middle" ` +
            `font-size="12" font-weight="650" fill="currentColor">${esc(p.label)}</text>` +
            `<text x="${p.x.toFixed(1)}" y="${(p.y + 12).toFixed(1)}" text-anchor="middle" ` +
            `font-size="10.5" font-weight="600" fill="currentColor" opacity="0.78">${esc(p.badge)}</text></g>`
          : `<text x="${p.x.toFixed(1)}" y="${(p.y + 4.5).toFixed(1)}" text-anchor="middle" ` +
            `font-size="12" font-weight="650" fill="currentColor">${esc(p.label)}</text></g>`);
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
      // Hovering previews a class; the inspector keeps the last highlighted class afterwards.
      g.addEventListener("mouseenter", () => {
        if (state.cls) return;
        highlightCone(tab.id, cls);
        if (tab.large && !state.cell) renderInspector(tab.id, cls);
      });
      g.addEventListener("mouseleave", () => {
        if (state.cls) return;
        clearCone(tab.id);
        if (tab.large && !state.cell) renderInspector(tab.id, inspPin[tab.id] || "");
      });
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
    const aux = st.aux && st.aux.length
      ? `<br/><span class="zoo-sub">using ${st.aux.map((a) =>
        `<a href="${esc(a.href)}"><code>${esc(a.decl)}</code></a>`).join(", ")}</span>` : "";
    if (st.kind === "complement") {
      const sub = st.via && st.via.length
        ? `<ol class="zoo-steps">${st.via.map(renderLibStep).join("")}</ol>` : "";
      const nonSub = st.nonVia ? `<div class="zoo-sub">${renderNonBlock(st.nonVia, true)}</div>` : "";
      const viaLink = link ? `<br/>${link}` : "";
      return `<li>${stmt} — by verified complement of <code>${esc(st.from)}</code>${viaLink}${aux}${sub}${nonSub}</li>`;
    }
    return `<li>${stmt}${link ? `<br/>${link}${aux}` : aux}</li>`;
  }

  function renderLitStep(st) {
    const stated = st.stated ? ` (from ${esc(st.stated)})` : "";
    const stmt = `<strong>${esc(st.lhs)} ${esc(st.rel)} ${esc(st.rhs)}</strong>${stated}`;
    if (st.kind === "complement") {
      const sub = st.via && st.via.length
        ? `<ol class="zoo-steps">${st.via.map(renderLitStep).join("")}</ol>` : "";
      const nonSub = st.nonVia ? `<div class="zoo-sub">${renderNonBlock(st.nonVia, false)}</div>` : "";
      return `<li>${stmt} — by complement of <code>${esc(st.from)}</code> (${esc(st.why)})` +
        `${st.source ? `; ${esc(st.source)}` : ""}${sub}${nonSub}</li>`;
    }
    return `<li>${stmt} — <span>${esc(st.source || "")}</span></li>`;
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
    const famCol = FAMILY_COLOR[c.family] || "#2a78d6";
    const h = has(hasseIndex, tabId) ? hasseIndex[tabId] : null;
    const cid = h ? h.memberToCluster[cls] : null;
    const cluster = h && cid ? h.clusters.find((cl) => cl.id === cid) : null;
    const peers = cluster ? cluster.members.filter((m) => m !== cls) : [];
    let body = `<div class="zoo-drawer-head"><h3>${esc(cls)}</h3>` +
      `<button type="button" class="zoo-drawer-close" aria-label="Close drawer">✕</button></div>` +
      `<div class="zoo-badge zoo-badge-fam" style="--fam-col:${esc(famCol)}">${esc(c.familyLabel)}</div>` +
      `<p class="zoo-sub">${esc(c.desc)}</p>` +
      (peers.length
        ? `<p class="zoo-sub"><strong>Equal in cluster (${cluster.eqProved ? "proved" : "literature"}):</strong> ` +
          peers.map((m) =>
            `<a href="#tab=${encodeURIComponent(tabId)}&cls=${encodeURIComponent(m)}" data-jump-cls="${esc(m)}">${esc(m)}</a>`
          ).join(", ") + `</p>`
        : "") +
      (declHtml ? `<p class="zoo-sub">API declaration: ${declHtml}</p>` : "") +
      (c.capture && c.capture.cls
        ? `<p class="zoo-sub">Captures <strong>${esc(c.capture.cls)}</strong> on ordered finite structures (${esc(c.capture.source)})` +
          (c.capture.href ? `: <a href="${esc(c.capture.href)}"><code>${esc(c.capture.decl)}</code></a>` : "; not yet formalized") +
          `</p>` : "") +
      (c.coClosed ? `<p class="zoo-sub">Complement: <strong>co-closed</strong> (${esc(c.coClosed)})` +
        (c.coClosedHref ? `: <a href="${esc(c.coClosedHref)}"><code>${esc(c.coClosedDecl)}</code></a>` : "") +
        `</p>` : "") +
      (c.complement ? `<p class="zoo-sub">Complement class: <strong>${esc(c.complement)}</strong></p>` : "");
    body += `<p class="zoo-sub"><strong>Contains (${c.down.length}):</strong> ` +
      (c.down.length ? c.down.map(esc).join(", ") : "none in this grid") + `</p>`;
    body += `<p class="zoo-sub"><strong>Contained in (${c.up.length}):</strong> ` +
      (c.up.length ? c.up.map(esc).join(", ") : "none in this grid") + `</p>`;
    const unformUp = c.up.filter((x) => !c.provedUp.includes(x));
    if (unformUp.length) {
      body += `<p class="zoo-sub"><strong>Unformalized supersets (✓):</strong> ` +
        unformUp.map((x) =>
          `<a href="#tab=${encodeURIComponent(tabId)}&cell=${encodeURIComponent(cls + ":" + x)}" data-jump="${esc(cls)}:${esc(x)}">${esc(x)}</a>`
        ).join(", ") + `</p>`;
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
    drawer.querySelectorAll("[data-jump-cls]").forEach((link) => {
      link.addEventListener("click", (ev) => {
        ev.preventDefault();
        selectClass(tabId, link.dataset.jumpCls, true);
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

  // ---- Highlighted-class inspector (large tabs show two lists instead of the N × N matrix) ----
  const STATUS_ORDER = ["eq", "proved", "chained", "known", "refuted", "refuted_chained", "false", "open"];
  const GROUP_LABEL = {
    eq: "Proved equal (=)",
    proved: "Direct theorem (✓)",
    chained: "Proved by chaining (✓*)",
    known: "Known in literature, not formalized ((✓))",
    refuted: "Proved non-inclusion (✗)",
    refuted_chained: "Propagated proved non-inclusion (✗*)",
    false: "Known non-inclusion, not formalized ((✗))",
    open: "Open problem (?)",
  };
  const inspFocus = {}; // class currently listed in each tab's inspector
  const inspPin = {}; // class chosen by click, dropdown, cell selection or URL; hover only previews

  function classMatches(tab, n, needle) {
    if (!needle) return true;
    const m = tab.classes[n];
    return n.toLowerCase().includes(needle) ||
      (m.decl && m.decl.toLowerCase().includes(needle)) ||
      (m.desc && m.desc.toLowerCase().includes(needle)) ||
      (m.familyLabel && m.familyLabel.toLowerCase().includes(needle));
  }

  function renderInspector(tabId, cls) {
    const host = document.getElementById(`insp-${tabId}`);
    const tab = has(TABS, tabId) ? TABS[tabId] : null;
    if (!host || !tab || !tab.large) return;
    const body = host.querySelector(".zoo-insp-body");
    const select = host.querySelector(".zoo-insp-select");
    if (!body) return;
    if (!cls || !has(tab.classes, cls)) {
      // No class highlighted: list every class (narrowed by the search box) to choose from.
      inspFocus[tabId] = "";
      if (select) select.value = "";
      body.innerHTML = `<div class="zoo-insp-pick"><h4>Choose a class</h4><div class="zoo-insp-items">` +
        tab.nodes.map((n) =>
          `<button type="button" class="zoo-insp-cls" data-x="${esc(n)}" ` +
          `title="${esc(tab.classes[n].desc || n)}">${esc(n)}</button>`
        ).join("") +
        `</div><p class="zoo-insp-empty" hidden>No class matches the search.</p></div>`;
      body.querySelectorAll(".zoo-insp-cls").forEach((btn) => {
        btn.addEventListener("click", () => selectClass(tabId, btn.dataset.x, true));
      });
      filterInspector(tabId);
      return;
    }
    inspFocus[tabId] = cls;
    if (select) select.value = cls;
    // "up": is cls ⊆ x (the row of cls); "down": is x ⊆ cls (the column of cls).
    const list = (dir) => {
      const groups = {};
      tab.nodes.forEach((x) => {
        if (x === cls) return;
        const a = dir === "up" ? cls : x;
        const b = dir === "up" ? x : cls;
        const key = `${a}:${b}`;
        if (!has(tab.cells, key)) return;
        const cell = tab.cells[key];
        (groups[cell.s] = groups[cell.s] || []).push({ x, a, b, cell });
      });
      return STATUS_ORDER.filter((st) => groups[st]).map((st) =>
        `<div class="zoo-insp-group" data-group="${st}"><div class="zoo-insp-glabel">${esc(GROUP_LABEL[st])} · ` +
        `<span class="zoo-insp-count">${groups[st].length}</span></div><div class="zoo-insp-items">` +
        groups[st].map(({ x, a, b, cell }) =>
          `<button type="button" class="zoo-insp-item ${(STATUS_INFO[cell.s] || ["", "open"])[1]}" ` +
          `data-a="${esc(a)}" data-b="${esc(b)}" data-x="${esc(x)}" data-status="${esc(cell.s)}" ` +
          `title="${esc(a)} ⊆ ${esc(b)}: ${esc((STATUS_INFO[cell.s] || [cell.s])[0])}">` +
          `<b>${esc(cell.m)}</b>${esc(x)}</button>`
        ).join("") + `</div></div>`
      ).join("") + `<p class="zoo-insp-empty" hidden>No entries match the current filter.</p>`;
    };
    body.innerHTML = `<div class="zoo-insp-cols">` +
      `<section data-dir="up"><h4>${esc(cls)} ⊆ X ? <span class="zoo-sub">(where ${esc(cls)} sits inside other classes)</span></h4>${list("up")}</section>` +
      `<section data-dir="down"><h4>X ⊆ ${esc(cls)} ? <span class="zoo-sub">(which classes sit inside ${esc(cls)})</span></h4>${list("down")}</section>` +
      `</div>`;
    body.querySelectorAll(".zoo-insp-item").forEach((btn) => {
      btn.addEventListener("click", () => selectCell(tabId, btn.dataset.a, btn.dataset.b));
    });
    filterInspector(tabId);
    if (state.cell) markInspectorCell(tabId, ...state.cell.split(":"));
  }

  function filterInspector(tabId) {
    const host = document.getElementById(`insp-${tabId}`);
    const tab = has(TABS, tabId) ? TABS[tabId] : null;
    if (!host || !tab) return;
    const needle = state.q.trim().toLowerCase();
    host.querySelectorAll(".zoo-insp-pick").forEach((pick) => {
      let any = false;
      pick.querySelectorAll(".zoo-insp-cls").forEach((btn) => {
        btn.hidden = !classMatches(tab, btn.dataset.x, needle);
        if (!btn.hidden) any = true;
      });
      const empty = pick.querySelector(".zoo-insp-empty");
      if (empty) empty.hidden = any;
    });
    host.querySelectorAll(".zoo-insp-cols > section").forEach((sec) => {
      let any = false;
      sec.querySelectorAll(".zoo-insp-group").forEach((g) => {
        let shown = 0;
        g.querySelectorAll(".zoo-insp-item").forEach((btn) => {
          const ok = matchesFilter(btn.dataset.status, state.filter) && classMatches(tab, btn.dataset.x, needle);
          btn.hidden = !ok;
          if (ok) shown++;
        });
        g.hidden = shown === 0;
        const count = g.querySelector(".zoo-insp-count");
        if (count) count.textContent = String(shown);
        if (shown) any = true;
      });
      const empty = sec.querySelector(".zoo-insp-empty");
      if (empty) empty.hidden = any;
    });
  }

  function markInspectorCell(tabId, a, b) {
    const host = document.getElementById(`insp-${tabId}`);
    if (!host) return;
    host.querySelectorAll(".zoo-insp-item").forEach((btn) => {
      btn.classList.toggle("cell-selected", btn.dataset.a === a && btn.dataset.b === b);
    });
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

  // The search box also fades diagram nodes with no matching member.
  function filterHasse(tab, needle) {
    const h = has(hasseIndex, tab.id) ? hasseIndex[tab.id] : null;
    if (!h) return;
    const keep = new Set(tab.nodes.filter((n) => classMatches(tab, n, needle)).map((n) => h.memberToCluster[n]));
    h.host.querySelectorAll(".h-node").forEach((g) => {
      g.classList.toggle("q-miss", !!needle && !keep.has(g.dataset.cluster));
    });
  }

  function applyFilters() {
    const tab = TABS[state.tab];
    if (!tab) return;
    filterHasse(tab, state.q.trim().toLowerCase());
    if (tab.large) { filterInspector(tab.id); return; }
    const table = document.querySelector(`table.grid[data-grid="${tab.id}"]`);
    if (!table) return;
    const needle = state.q.trim().toLowerCase();
    const keep = new Set(tab.nodes.filter((n) => classMatches(tab, n, needle)));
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
    if (tab.large) {
      if (inspPin[tabId] !== a && inspPin[tabId] !== b) inspPin[tabId] = a;
      if (inspFocus[tabId] !== inspPin[tabId]) renderInspector(tabId, inspPin[tabId]);
      markInspectorCell(tabId, a, b);
    }
    openCellDrawer(tabId, a, b);
    writeHash();
  }

  function selectClass(tabId, cls, forceOpen = false) {
    if (state.tab !== tabId) setTab(tabId);
    const tab = has(TABS, tabId) ? TABS[tabId] : null;
    if (!tab || !has(tab.classes, cls)) return;
    if (!forceOpen && state.cls === cls) {
      inspPin[tabId] = "";
      renderInspector(tabId, "");
      closeDrawer();
      return;
    }
    state.cls = cls;
    state.cell = "";
    document.querySelectorAll(".cell-selected").forEach((el) => el.classList.remove("cell-selected"));
    highlightCone(tabId, cls);
    inspPin[tabId] = cls;
    renderInspector(tabId, cls);
    openClassDrawer(tabId, cls);
    writeHash();
  }

  function unpinAll(except = "") {
    DATA.tabs.forEach((t) => {
      if (!t.large || t.id === except) return;
      inspPin[t.id] = "";
      renderInspector(t.id, "");
    });
  }

  // ---- Wire DOM listeners -----------------------------------------------------------------
  DATA.tabs.forEach(renderHasse);

  document.querySelectorAll("[data-tab-btn]").forEach((btn) => {
    btn.addEventListener("click", () => {
      state.cell = "";
      state.cls = "";
      if (drawer) drawer.hidden = true;
      document.querySelectorAll(".cell-selected").forEach((el) => el.classList.remove("cell-selected"));
      Object.keys(TABS).forEach(clearCone);
      unpinAll();
      setTab(btn.dataset.tabBtn);
      writeHash();
    });
  });

  document.querySelectorAll(".zoo-insp-select").forEach((sel) => {
    sel.addEventListener("change", () => {
      const tabId = sel.closest("[data-insp]").dataset.insp;
      if (sel.value) selectClass(tabId, sel.value, true);
      else { inspPin[tabId] = ""; renderInspector(tabId, ""); closeDrawer(); }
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
  // The hash is the whole state: every call reconciles drawer, highlights and inspector with it.
  function applyHash() {
    const h = parseHash();
    const tabId = Object.hasOwn(TABS, h.tab) ? h.tab : DATA.tabs[0].id;
    const tab = TABS[tabId];
    state.filter = ["all", "proved", "open-targets", "separations", "open"].includes(h.filter)
      ? h.filter : "all";
    state.q = h.q || "";
    if (searchInput) searchInput.value = state.q;
    document.querySelectorAll("[data-filter]").forEach((b) => {
      b.setAttribute("aria-pressed", String(b.dataset.filter === state.filter));
    });
    state.cell = "";
    state.cls = "";
    if (drawer) drawer.hidden = true;
    document.querySelectorAll(".cell-selected").forEach((el) => el.classList.remove("cell-selected"));
    Object.keys(TABS).forEach(clearCone);
    setTab(tabId);
    const [a, b] = h.cell && h.cell.includes(":") ? h.cell.split(":", 2) : ["", ""];
    const cell = a && Object.hasOwn(tab.cells, `${a}:${b}`) && a !== b;
    const cls = h.cls && Object.hasOwn(tab.classes, h.cls) ? h.cls : "";
    if (tab.large) {
      // Same pin as a fresh load: the cell's named class, else its first class; then cls, then insp.
      let pin = "";
      if (cell) pin = cls === a || cls === b ? cls : a;
      else if (cls) pin = cls;
      else if (h.insp && Object.hasOwn(tab.classes, h.insp)) pin = h.insp;
      unpinAll(tabId);
      inspPin[tabId] = pin;
      renderInspector(tabId, pin);
    } else {
      unpinAll();
    }
    if (cell) selectCell(tabId, a, b);
    else if (cls) selectClass(tabId, cls, true);
  }

  window.__csfCiteContext = () => {
    const tab = has(TABS, state.tab) ? TABS[state.tab] : null;
    const tabTitle = (tab && tab.title) || "Complexity class inclusions";
    if (state.cell && state.cell.includes(":")) {
      const [a, b] = state.cell.split(":", 2);
      return {
        label: "This relation",
        title: `${a} vs ${b} — ${tabTitle}`,
        keySuffix: `class_${a}_vs_${b}`,
      };
    }
    if (state.cls) {
      return {
        label: "This class",
        title: `${state.cls} — ${tabTitle}`,
        keySuffix: `class_${state.cls}`,
      };
    }
    if (tab && state.tab && state.tab !== "uniform") {
      return {
        label: "This view",
        title: `${tabTitle} — Complexity class inclusions`,
        keySuffix: `class_inclusions_${state.tab}`,
      };
    }
    return null;
  };

  window.addEventListener("hashchange", applyHash);
  applyHash();
})();
