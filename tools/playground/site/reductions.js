// Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Samuel Schlesinger
//
// Karp Reduction & Witness Mapper + Multi-Tape TM Bit Encoding Inspector.
// Mirrors CslibFrontier/Computability/Complexity/Problems/{ThreeSAT,IndependentSet,Clique,
// VertexCover,Graph}.lean and Turing.MultiTapeTM.{encBool,encNat,frame,encPair,encList}.
"use strict";

(function (root) {
  // ---- Exact Mathlib Nat.pair / Nat.unpair (Szudzik pairing) ---------------------------------
  function natPair(a, b) {
    return a < b ? b * b + a : a * a + a + b;
  }

  function natUnpair(n) {
    const s = Math.floor(Math.sqrt(n));
    return n - s * s < s ? [n - s * s, s] : [s, n - s * s - s];
  }

  // ---- Exact Multi-Tape TM Bit Encodings (Turing.MultiTapeTM) --------------------------------
  // encBool b = [b]; encNat n = n.bits (LSB-first, encNat 0 = []);
  // frame w = [true, w_0, true, w_1, ..., false] (length 2|w| + 1);
  // encPair e1 e2 (a, b) = frame (e1 a) ++ e2 b;
  // encList e xs = xs.flatMap (frame ∘ e).
  const encBool = (b) => [Boolean(b)];

  function encNat(n) {
    if (!Number.isInteger(n) || n < 0) throw new Error("encNat expects a natural number");
    const bits = [];
    let x = n;
    while (x > 0) {
      bits.push((x & 1) === 1);
      x = Math.floor(x / 2);
    }
    return bits;
  }

  function frame(w) {
    const out = [];
    for (let i = 0; i < w.length; i++) {
      out.push(true, Boolean(w[i]));
    }
    out.push(false);
    return out;
  }

  // Produce tagged bits ("marker" | "data" | "term") so the UI can colour framing structure.
  function frameTagged(w, label) {
    const out = [];
    for (let i = 0; i < w.length; i++) {
      out.push({ bit: true, role: "marker", label });
      out.push({ bit: Boolean(w[i]), role: "data", label });
    }
    out.push({ bit: false, role: "term", label });
    return out;
  }

  function unframe(bits, offset = 0) {
    const data = [];
    let i = offset;
    while (i < bits.length) {
      if (!bits[i]) return { word: data, next: i + 1 };
      if (i + 1 >= bits.length) throw new Error("Truncated framed word");
      data.push(bits[i + 1]);
      i += 2;
    }
    throw new Error("Missing frame terminator");
  }

  const encPair = (enc1, enc2) => ([a, b]) => frame(enc1(a)).concat(enc2(b));
  const encList = (enc) => (xs) => {
    const out = [];
    for (const x of xs) {
      const f = frame(enc(x));
      for (let i = 0; i < f.length; i++) out.push(f[i]);
    }
    return out;
  };

  const encLit = encPair(encNat, encBool);
  const encClause = encList(encLit);
  const encCNF = encList(encClause);
  const encEdge = encPair(encNat, encNat);
  const encEdgeList = encList(encEdge);

  // Fast exact bit-length formulas (avoiding materializing huge directed edge-list arrays).
  const encNatLen = (n) => (n === 0 ? 0 : Math.floor(Math.log2(n)) + 1);
  const frameLen = (k) => 2 * k + 1;
  const encPairLen = (k1, k2) => 2 * k1 + 1 + k2;

  function encGraph(g) {
    return frame(encList(encNat)(g.vertices)).concat(encEdgeList(g.edges));
  }

  function encGraphLen(g) {
    let vListLen = 0;
    for (const v of g.vertices) vListLen += frameLen(encNatLen(v));
    let eListLen = 0;
    for (const [u, w] of g.edges) eListLen += frameLen(encPairLen(encNatLen(u), encNatLen(w)));
    return frameLen(vListLen) + eListLen;
  }

  function encSizedGraph(inst) {
    // encCliqueInstance, encIndependentSetInstance and encVertexCoverInstance all have the exact
    // enc_structure layout: frame (encGraph G) ++ encNat target.
    return frame(encGraph(inst.graph)).concat(encNat(inst.target));
  }

  function encSizedGraphLen(inst) {
    return frameLen(encGraphLen(inst.graph)) + encNatLen(inst.target);
  }

  const bitsToString = (bits) => bits.map((b) => (b ? "1" : "0")).join("");

  // ---- CNF representation & parser (Cslib.Logic.PL.CNF ℕ) ------------------------------------
  // Literal: [varNat, polarityBool], 0-indexed as in CNF ℕ (displayed as x₀, x₁, … or x₁, x₂, …).
  function evalLit(sigma, lit) {
    return Boolean(sigma[lit[0]]) === lit[1];
  }
  const evalClause = (sigma, c) => c.some((l) => evalLit(sigma, l));
  const evalCNF = (sigma, phi) => phi.every((c) => evalClause(sigma, c));

  function cnfVars(phi) {
    const s = new Set();
    for (const c of phi) for (const [v] of c) s.add(v);
    return Array.from(s).sort((a, b) => a - b);
  }

  function isThreeCNF(phi) {
    return phi.every((c) => c.length <= 3);
  }

  function formatLit(lit) {
    return `${lit[1] ? "" : "¬"}x${lit[0] + 1}`;
  }

  // Parse flexible 3-CNF input:
  //   "(x1 | ~x2 | x3) & (~x1 | x2 | x3)"  OR  "(x1 ∨ ¬x2 ∨ x3) ∧ ..."  OR  DIMACS "1 -2 3 0".
  function parseFormula(text) {
    const trimmed = text.trim();
    if (!trimmed) throw new Error("Enter at least one clause, e.g. (x1 ∨ ¬x2 ∨ x3) ∧ (¬x1 ∨ x2)");
    // Detect DIMACS integer style
    if (/^[0-9\-\s]+$/.test(trimmed)) {
      const nums = trimmed.split(/\s+/).filter(Boolean).map(Number);
      const clauses = [];
      let cur = [];
      for (const n of nums) {
        if (!Number.isInteger(n)) throw new Error("Invalid integer in formula");
        if (n === 0) {
          if (cur.length > 0) { clauses.push(cur); cur = []; }
        } else {
          const v = Math.abs(n) - 1;
          if (v > 11) throw new Error("Keep variables between x1 and x12 for interactive layout");
          cur.push([v, n > 0]);
        }
      }
      if (cur.length > 0) clauses.push(cur);
      if (clauses.length === 0) throw new Error("No clauses found");
      if (clauses.length > 8) throw new Error("Use at most 8 clauses so the gadget graph stays legible");
      clauses.forEach((c, idx) => {
        if (c.length > 4) {
          throw new Error(`Clause ${idx + 1} has ${c.length} literals (use ≤ 3 for 3SAT, max 4)`);
        }
      });
      return clauses;
    }

    const rawClauses = trimmed.split(/\s*(?:∧|&&|&|;|\n)\s*/).filter(Boolean);
    if (rawClauses.length > 8) throw new Error("Use at most 8 clauses so the gadget graph stays legible");
    const clauses = rawClauses.map((rc, idx) => {
      const body = rc.trim().replace(/^\(/, "").replace(/\)$/, "").trim();
      if (!body) throw new Error(`Clause ${idx + 1} is empty`);
      const parts = body.split(/\s*(?:∨|\|\||\||,|\bOR\b)\s*/i).filter(Boolean);
      if (parts.length > 4) throw new Error(`Clause ${idx + 1} has ${parts.length} literals (use ≤ 3 for 3SAT, max 4)`);
      return parts.map((tok) => {
        const m = tok.trim().match(/^(?:(¬|~|!|-|\bnot\s+)\s*)?(?:x_?)?([1-9][0-9]*)$/i);
        if (!m) throw new Error(`Cannot parse literal '${tok}' in clause ${idx + 1} (try x1, ¬x2, ~x3)`);
        if (m[2].length > 3 || Number(m[2]) - 1 > 11) {
          throw new Error(`Variable x${m[2].slice(0, 6)} too large (use x1..x12)`);
        }
        const v = Number(m[2]) - 1;
        return [v, !m[1]];
      });
    });
    return clauses;
  }

  // ---- Exact Karp Reduction (SAT.toIndependentSet, independentSetToClique, toVertexCover) ----
  function occurrences(phi) {
    const out = [];
    phi.forEach((c, i) => {
      c.forEach((lit, j) => {
        out.push({ idx: out.length, clause: i, pos: j, lit, vertex: natPair(i, j) });
      });
    });
    return out;
  }

  function occConflict(a, b) {
    const sameClause = a.clause === b.clause && a.pos !== b.pos;
    const compLit = a.lit[0] === b.lit[0] && a.lit[1] !== b.lit[1];
    return sameClause || compLit;
  }

  function conflictReason(a, b) {
    if (a.idx === b.idx) return null;
    if (a.clause === b.clause) return "clause";
    if (a.lit[0] === b.lit[0] && a.lit[1] !== b.lit[1]) return "complement";
    return null;
  }

  // Graph.compl (CslibFrontier/Computability/Complexity/Problems/Clique.lean)
  function graphCompl(g) {
    const edgeSet = new Set(g.edges.map(([u, v]) => `${u},${v}`));
    const edges = [];
    for (const u of g.vertices) {
      for (const v of g.vertices) {
        if (u !== v && !edgeSet.has(`${u},${v}`) && !edgeSet.has(`${v},${u}`)) {
          edges.push([u, v]);
        }
      }
    }
    return { vertices: g.vertices.slice(), edges };
  }

  // Complete reduction bundle for φ : CNF ℕ.
  function compileReduction(phi) {
    const occs = occurrences(phi);
    const vertices = occs.map((o) => o.vertex);
    const conflictDirected = [];
    const conflictUndirected = [];
    const cliqueUndirected = [];

    for (let a = 0; a < occs.length; a++) {
      for (let b = 0; b < occs.length; b++) {
        if (occConflict(occs[a], occs[b])) {
          conflictDirected.push([occs[a].vertex, occs[b].vertex]);
          if (a < b) {
            conflictUndirected.push({ a, b, reason: conflictReason(occs[a], occs[b]) });
          }
        } else if (a < b) {
          cliqueUndirected.push({ a, b });
        }
      }
    }

    // SAT.toIndependentSet φ
    const indepInst = { graph: { vertices, edges: conflictDirected }, target: phi.length };
    // independentSetToClique (SAT.toIndependentSet φ)
    const cliqueGraph = graphCompl(indepInst.graph);
    const cliqueInst = { graph: cliqueGraph, target: phi.length };
    // IndependentSet.toVertexCover (SAT.toIndependentSet φ)
    const nDistinct = new Set(vertices).size;
    const vcTarget = indepInst.target <= nDistinct ? nDistinct - indepInst.target : nDistinct + 1;
    const vcInst = { graph: indepInst.graph, target: vcTarget };

    // Exact bit lengths of all formalized encodings
    const cnfBits = encCNF(phi);
    const encoding = {
      cnfBits,
      cnfLen: cnfBits.length,
      indepLen: encSizedGraphLen(indepInst),
      cliqueLen: encSizedGraphLen(cliqueInst),
      vcLen: encSizedGraphLen(vcInst),
      numVars: cnfVars(phi).length,
      numClauses: phi.length,
      numVertices: occs.length,
      numConflictUndirected: conflictUndirected.length,
      numCliqueUndirected: cliqueUndirected.length,
      is3CNF: isThreeCNF(phi),
    };

    return {
      phi, occs, k: phi.length, n: occs.length, vcTarget,
      indepInst, cliqueInst, vcInst,
      conflictUndirected, cliqueUndirected, encoding,
    };
  }

  // Forward witness map (countSat_mem_IndependentSet): pick first satisfied occurrence per clause.
  function witnessFromAssignment(red, sigma) {
    const picked = [];
    const unsatClauses = [];
    red.phi.forEach((c, ci) => {
      const pos = c.findIndex((lit) => evalLit(sigma, lit));
      if (pos >= 0) {
        const occ = red.occs.find((o) => o.clause === ci && o.pos === pos);
        picked.push(occ.idx);
      } else {
        unsatClauses.push(ci);
      }
    });
    const pickedSet = new Set(picked);
    const cover = red.occs.map((o) => o.idx).filter((idx) => !pickedSet.has(idx));
    return {
      cliqueIndices: picked,
      indepIndices: picked,
      coverIndices: cover,
      unsatClauses,
      isFullWitness: picked.length === red.k,
    };
  }

  // Backward witness map (SAT.exists_card_add_countUnsat_le, line 204):
  // σ x := decide (∃ v ∈ S, (occ v).lit = (x, true)).
  function verifySelection(red, selectedIndices) {
    const sel = Array.from(new Set(selectedIndices)).filter((i) => i >= 0 && i < red.n).sort((a, b) => a - b);
    const selSet = new Set(sel);
    const conflicts = [];
    for (let i = 0; i < sel.length; i++) {
      for (let j = i + 1; j < sel.length; j++) {
        const oa = red.occs[sel[i]], ob = red.occs[sel[j]];
        const reason = conflictReason(oa, ob);
        if (reason) conflicts.push({ a: sel[i], b: sel[j], reason });
      }
    }
    const isClique = conflicts.length === 0; // clique in G_Clique == independent set in G_IS
    const isKClique = isClique && sel.length === red.k;

    const cover = red.occs.map((o) => o.idx).filter((i) => !selSet.has(i));
    const uncoveredEdges = red.conflictUndirected.filter((e) => selSet.has(e.a) && selSet.has(e.b));
    const isValidCover = uncoveredEdges.length === 0;
    const isTargetCover = isValidCover && cover.length === red.vcTarget;

    const coveredClauses = new Set(sel.map((i) => red.occs[i].clause));
    const missingClauses = [];
    for (let ci = 0; ci < red.k; ci++) if (!coveredClauses.has(ci)) missingClauses.push(ci);

    const extracted = {};
    for (const v of cnfVars(red.phi)) extracted[v] = false;
    for (const idx of sel) {
      const [v, pol] = red.occs[idx].lit;
      if (pol) extracted[v] = true;
    }
    const satCount = red.phi.filter((c) => evalClause(extracted, c)).length;

    return {
      selected: sel,
      conflicts,
      isClique,
      isKClique,
      cover,
      uncoveredEdges,
      isValidCover,
      isTargetCover,
      missingClauses,
      extractedAssignment: extracted,
      satCount,
      satisfiesAll: isClique && satCount === red.k,
    };
  }

  // Exact solver over small formulas (≤ 12 vars) proving SAT.le_indepNum_toIndependentSet_iff:
  // ω(G_Clique) = α(G_IS) = max_σ (satisfied clauses of φ), τ(G_IS) = |V| - α(G_IS).
  function analyzeOptimum(red) {
    const vars = cnfVars(red.phi);
    if (vars.length === 0) {
      const sat = evalCNF({}, red.phi);
      return { satisfiable: sat, bestSigma: {}, maxClique: sat ? red.k : 0, minVertexCover: red.n - (sat ? red.k : 0) };
    }
    let bestCount = -1, bestSigma = {};
    const total = 1 << vars.length;
    for (let mask = 0; mask < total; mask++) {
      const sigma = {};
      for (let i = 0; i < vars.length; i++) sigma[vars[i]] = ((mask >> i) & 1) === 1;
      let c = 0;
      for (let ci = 0; ci < red.phi.length; ci++) if (evalClause(sigma, red.phi[ci])) c++;
      if (c > bestCount) {
        bestCount = c;
        bestSigma = sigma;
        if (c === red.k) break;
      }
    }
    return {
      satisfiable: bestCount === red.k,
      bestSigma,
      maxClique: bestCount,
      minVertexCover: red.n - bestCount,
    };
  }

  // Annotated sample encoding of the first literal or custom (n, b) pair for the inspector.
  function explainEncPairNatBool(n, b) {
    const nb = encNat(n);
    const tagged = frameTagged(nb, `frame(encNat ${n})`).concat([{ bit: Boolean(b), role: "tail", label: `encBool ${b}` }]);
    return {
      n, b,
      natBits: nb,
      pairBits: tagged.map((t) => t.bit),
      tagged,
      lengthFormula: `2·|encNat ${n}| + 1 + |encBool ${b}| = 2·${nb.length} + 1 + 1 = ${tagged.length}`,
    };
  }

  // ---- Presets -------------------------------------------------------------------------------
  const PRESETS = [
    {
      id: "karp-3sat",
      label: "Karp 3-clause 3SAT (SAT)",
      formula: "(x1 ∨ ¬x2 ∨ x3) ∧ (¬x1 ∨ x2 ∨ x3) ∧ (¬x1 ∨ ¬x2 ∨ ¬x3)",
      blurb: "3 clauses, 9 literal occurrences: a 3-clique in G_Clique (= 3-independent set in G_IS) picks one true literal per clause with no xᵢ / ¬xᵢ clash, leaving a 9 − 3 = 6-vertex cover of G_IS.",
    },
    {
      id: "forced-chain",
      label: "Forced implication chain (SAT)",
      formula: "(x1) ∧ (¬x1 ∨ x2) ∧ (¬x2 ∨ x3) ∧ (¬x1 ∨ ¬x3 ∨ x4)",
      blurb: "Every clause has width ≤ 3 (ThreeSAT). Only x1 = x2 = x3 = x4 = true satisfies all 4 clauses — producing the unique 4-clique in G_Clique!",
    },
    {
      id: "unsat-2cnf",
      label: "All 4 clauses on x1, x2 (UNSAT)",
      formula: "(x1 ∨ x2) ∧ (x1 ∨ ¬x2) ∧ (¬x1 ∨ x2) ∧ (¬x1 ∨ ¬x2)",
      blurb: "Unsatisfiable! Target clique size is k = 4, but ω(G_Clique) = α(G_IS) = 3 (at most 3 clauses satisfied) and minimum vertex cover is 8 − 3 = 5 > 4. Try clicking 4 vertices to see the unavoidable conflict!",
    },
    {
      id: "unsat-3sat",
      label: "Compact 3SAT refutation (UNSAT)",
      formula: "(x1 ∨ x1 ∨ x2) ∧ (x1 ∨ ¬x2 ∨ ¬x2) ∧ (¬x1 ∨ x2) ∧ (¬x1 ∨ ¬x2)",
      blurb: "Unsatisfiable 3-CNF on 10 occurrence vertices: every 3-vertex clique leaves one clause uncovered, and adding any vertex from the 4th clause triggers a complementary-literal edge.",
    },
    {
      id: "multi-witness",
      label: "4-clause 3SAT ring (SAT)",
      formula: "(x1 ∨ x2 ∨ x3) ∧ (¬x1 ∨ ¬x2 ∨ x3) ∧ (x1 ∨ ¬x3 ∨ ¬x2) ∧ (¬x1 ∨ x2 ∨ ¬x3)",
      blurb: "12 occurrence vertices arranged in 4 clause clusters. Click vertices directly in 'Manual Clique' mode to watch SAT.exists_card_add_countUnsat_le extract a satisfying Boolean assignment!",
    },
  ];

  // ---- Interactive SVG + Inspector UI --------------------------------------------------------
  function layoutGadget(red) {
    const W = 560, H = 460, cx = W / 2, cy = H / 2;
    const k = Math.max(1, red.k);
    const R = k === 1 ? 0 : 136;
    const subR = k <= 4 ? 36 : 28;
    const coords = new Array(red.n);
    const clusters = [];

    for (let ci = 0; ci < red.k; ci++) {
      const ang = -Math.PI / 2 + (2 * Math.PI * ci) / k;
      const gx = cx + R * Math.cos(ang);
      const gy = cy + R * Math.sin(ang);
      clusters.push({ ci, gx, gy, r: subR + 22 });
      const group = red.occs.filter((o) => o.clause === ci);
      group.forEach((o, j) => {
        if (group.length === 1) {
          coords[o.idx] = { x: gx, y: gy };
        } else {
          const a2 = ang + Math.PI + (2 * Math.PI * j) / group.length;
          coords[o.idx] = { x: gx + subR * Math.cos(a2), y: gy + subR * Math.sin(a2) };
        }
      });
    }
    return { W, H, coords, clusters };
  }

  function mount(container, ctx) {
    const { esc, apiLink, guideLink, copyText, leanWebUrl, snippets, setPresetHash } = ctx;
    let state = {
      presetId: PRESETS[0].id,
      formulaText: PRESETS[0].formula,
      blurb: PRESETS[0].blurb,
      graphView: "clique", // "clique" (G_Clique) | "conflict" (G_IS / VertexCover)
      mode: "assignment", // "assignment" (forward) | "manual" (backward)
      sigma: {},
      selected: [],
      inspNat: 5,
      inspBool: true,
    };
    let formulaTimer = null;

    function initForFormula(text, blurb, presetId) {
      state.formulaText = text;
      if (blurb !== undefined) state.blurb = blurb;
      if (presetId !== undefined) state.presetId = presetId;
      try {
        const phi = parseFormula(text);
        const red = compileReduction(phi);
        const opt = analyzeOptimum(red);
        state.sigma = { ...opt.bestSigma };
        state.selected = witnessFromAssignment(red, state.sigma).cliqueIndices;
        state.mode = "assignment";
      } catch (_e) { /* shown inline on render */ }
    }

    initForFormula(PRESETS[0].formula, PRESETS[0].blurb, PRESETS[0].id);

    function renderSVG(red, check) {
      const { W, H, coords, clusters } = layoutGadget(red);
      const selSet = new Set(check.selected);
      const coverSet = new Set(check.cover);
      const conflictPairSet = new Set(check.conflicts.map((c) => `${Math.min(c.a, c.b)},${Math.max(c.a, c.b)}`));

      let svg = `<svg viewBox="0 0 ${W} ${H}" class="gadget-svg" role="img" aria-label="Karp clause-gadget graph">`;

      // Clause cluster halos
      clusters.forEach((cl) => {
        const covered = check.selected.some((i) => red.occs[i].clause === cl.ci);
        svg += `<circle cx="${cl.gx.toFixed(1)}" cy="${cl.gy.toFixed(1)}" r="${cl.r}" ` +
          `fill="var(--hover)" stroke="${covered ? "var(--s3)" : "var(--axis)"}" stroke-dasharray="${covered ? "none" : "4 3"}" stroke-width="1.2"/>`;
        const ly = cl.gy < H / 2 ? cl.gy - cl.r - 6 : cl.gy + cl.r + 13;
        svg += `<text x="${cl.gx.toFixed(1)}" y="${ly.toFixed(1)}" text-anchor="middle" font-size="11.5" font-weight="600" fill="var(--ink2)">C${cl.ci + 1}</text>`;
      });

      // Edges
      if (state.graphView === "clique") {
        // Non-clique compatibility edges faint; clique edges between selected vertices bold.
        red.cliqueUndirected.forEach(({ a, b }) => {
          const both = selSet.has(a) && selSet.has(b);
          svg += `<line x1="${coords[a].x.toFixed(1)}" y1="${coords[a].y.toFixed(1)}" ` +
            `x2="${coords[b].x.toFixed(1)}" y2="${coords[b].y.toFixed(1)}" ` +
            `stroke="${both ? "var(--s1)" : "var(--line)"}" stroke-width="${both ? 2.6 : 0.85}" opacity="${both ? 0.95 : 0.55}"/>`;
        });
        // Highlight any forbidden pair selected together (missing edge in G_Clique!)
        check.conflicts.forEach(({ a, b }) => {
          svg += `<line x1="${coords[a].x.toFixed(1)}" y1="${coords[a].y.toFixed(1)}" ` +
            `x2="${coords[b].x.toFixed(1)}" y2="${coords[b].y.toFixed(1)}" ` +
            `stroke="var(--critical)" stroke-width="2.8" stroke-dasharray="5 3"/>`;
        });
      } else {
        // Conflict graph G_IS: clause edges + complementary-literal edges; uncovered edges glow red!
        red.conflictUndirected.forEach(({ a, b, reason }) => {
          const uncov = conflictPairSet.has(`${a},${b}`);
          const stroke = uncov ? "var(--critical)" : (reason === "clause" ? "var(--ink2)" : "var(--s2)");
          svg += `<line x1="${coords[a].x.toFixed(1)}" y1="${coords[a].y.toFixed(1)}" ` +
            `x2="${coords[b].x.toFixed(1)}" y2="${coords[b].y.toFixed(1)}" ` +
            `stroke="${stroke}" stroke-width="${uncov ? 3 : 1.4}" ` +
            `stroke-dasharray="${reason === "complement" && !uncov ? "4 2" : "none"}" opacity="${uncov ? 1 : 0.72}"/>`;
        });
      }

      // Vertices (clickable & keyboard focusable)
      red.occs.forEach((o) => {
        const p = coords[o.idx];
        const inSel = selSet.has(o.idx);
        const inCov = coverSet.has(o.idx);
        const inBad = check.conflicts.some((c) => c.a === o.idx || c.b === o.idx);
        let fill = "var(--raised)", stroke = "var(--axis)", textFill = "var(--ink)";
        if (inBad) {
          fill = "var(--node-bad-bg)"; stroke = "var(--node-bad-bg)"; textFill = "var(--node-bad-fg)";
        } else if (state.graphView === "clique" && inSel) {
          fill = "var(--node-clique-bg)"; stroke = "var(--node-clique-bg)"; textFill = "var(--node-clique-fg)";
        } else if (state.graphView === "conflict") {
          if (inSel) { fill = "var(--node-indep-bg)"; stroke = "var(--node-indep-bg)"; textFill = "var(--node-indep-fg)"; }
          else if (inCov) { fill = "var(--s4)"; stroke = "var(--s4)"; textFill = "#0b0b0b"; }
        }
        const label = formatLit(o.lit);
        svg += `<g class="svg-node" tabindex="0" role="button" data-vidx="${o.idx}" ` +
          `aria-label="Clause ${o.clause + 1} literal ${label} (vertex id ${o.vertex}), ${inSel ? "selected in clique" : "in vertex cover"}">` +
          `<circle cx="${p.x.toFixed(1)}" cy="${p.y.toFixed(1)}" r="16" fill="${fill}" stroke="${stroke}" stroke-width="2"/>` +
          `<text x="${p.x.toFixed(1)}" y="${(p.y + 4).toFixed(1)}" text-anchor="middle" font-size="11" font-weight="650" fill="${textFill}">${esc(label)}</text>` +
          `</g>`;
      });

      svg += `</svg>`;
      return svg;
    }

    function render() {
      if (formulaTimer !== null) { clearTimeout(formulaTimer); formulaTimer = null; }
      let phi = null, parseErr = null, red = null, opt = null, check = null;
      try {
        phi = parseFormula(state.formulaText);
        red = compileReduction(phi);
        opt = analyzeOptimum(red);
        if (state.mode === "assignment") {
          state.selected = witnessFromAssignment(red, state.sigma).cliqueIndices;
        }
        check = verifySelection(red, state.selected);
      } catch (e) {
        parseErr = e.message;
      }

      const presetBtns = PRESETS.map((p) =>
        `<button class="chip" type="button" data-preset="${esc(p.id)}" aria-pressed="${p.id === state.presetId}">${esc(p.label)}</button>`
      ).join("");

      let bodyHtml = "";
      if (parseErr) {
        bodyHtml = `<div class="callout callout-bad"><b>Formula error:</b> ${esc(parseErr)}</div>`;
      } else {
        const vars = cnfVars(phi);
        const activeSigma = state.mode === "assignment" ? state.sigma : check.extractedAssignment;
        const varBtns = vars.map((v) => {
          const val = Boolean(activeSigma[v]);
          return `<button class="chip mono" type="button" data-var="${v}" aria-pressed="${val}">` +
            `x${v + 1} = <b>${val ? "T" : "F"}</b></button>`;
        }).join("");

        const activeSatCount = phi.filter((c) => evalClause(activeSigma, c)).length;
        const clauseChips = phi.map((c, ci) => {
          const okC = evalClause(activeSigma, c);
          return `<span class="pill ${okC ? "pill-good" : "pill-bad"} mono">C${ci + 1}: (${c.map(formatLit).join(" ∨ ")}) ${okC ? "✓" : "✕"}</span>`;
        }).join(" ");

        let statusBanner = "";
        if (check.isKClique) {
          statusBanner = `<div class="callout callout-good small">
            <b>Valid witness chain!</b> Selected <b>${check.selected.length}-clique</b> in <code>G_Clique</code>
            ⇔ <b>${check.selected.length}-independent set</b> in <code>G_IS</code>
            ⇔ complementary <b>${check.cover.length}-vertex cover</b> <code>V \\ S</code> meeting all ${red.encoding.numConflictUndirected} conflict edges
            ⇔ extracted assignment satisfies all <b>${red.k}/${red.k}</b> clauses!</div>`;
        } else if (check.conflicts.length > 0) {
          const c0 = check.conflicts[0];
          const oa = red.occs[c0.a], ob = red.occs[c0.b];
          const why = c0.reason === "clause"
            ? `both lie in clause C${oa.clause + 1}`
            : `${formatLit(oa.lit)} and ${formatLit(ob.lit)} are complementary literals`;
          statusBanner = `<div class="callout callout-bad small">
            <b>Not a clique / cover invalidated:</b> ${check.conflicts.length} conflict(s) — e.g.
            <code>${esc(formatLit(oa.lit))}</code> (C${oa.clause + 1}) and <code>${esc(formatLit(ob.lit))}</code> (C${ob.clause + 1})
            cannot both be chosen (${esc(why)}). Equivalently, that conflict edge is uncovered by <code>V \\ S</code>!</div>`;
        } else {
          const unsatNote = !opt.satisfiable
            ? ` Because φ is <b>UNSAT</b>, no ${red.k}-clique exists: maximum clique is <code>ω = ${opt.maxClique} &lt; ${red.k}</code> and minimum vertex cover is <code>τ = ${opt.minVertexCover} &gt; ${red.vcTarget}</code> (${apiLink("CslibFrontier/Computability/Complexity/Problems/IndependentSet", "Cslib.Complexity.SAT.le_indepNum_toIndependentSet_iff", "le_indepNum_toIndependentSet_iff")}).`
            : ` Click a compatible vertex in clause ${check.missingClauses.map((i) => "C" + (i + 1)).join(", ")} to complete a ${red.k}-clique.`;
          statusBanner = `<div class="callout callout-warn small">
            <b>Conflict-free subset of size ${check.selected.length}/${red.k}</b> (complement covers all conflict edges with ${check.cover.length} &gt; ${red.vcTarget} vertices).${unsatNote}</div>`;
        }

        // Encoding inspector
        const enc = red.encoding;
        const pairDemo = explainEncPairNatBool(state.inspNat, state.inspBool);
        const bitSpans = pairDemo.tagged.map((t) =>
          `<span class="bit bit-${t.role}" title="${esc(t.label)} (${t.role})">${t.bit ? "1" : "0"}</span>`
        ).join("");
        const cnfPreview = bitsToString(enc.cnfBits.slice(0, 96)) + (enc.cnfBits.length > 96 ? "…" : "");

        bodyHtml = `
          <div class="tiles" style="margin:12px 0">
            <div class="card tile"><span class="label">3-CNF Formula φ</span>
              <span class="value num">${opt.satisfiable ? "SAT" : "UNSAT"}</span>
              <span class="note">${red.k} clauses · ${enc.numVars} vars · ${enc.is3CNF ? "width ≤ 3 (ThreeSAT)" : "general CNF (SAT)"}</span></div>
            <div class="card tile"><span class="label">k-Clique target (G_Clique)</span>
              <span class="value num">k = ${red.k}</span>
              <span class="note">${red.n} vertices · ${enc.numCliqueUndirected} edges · max ω = ${opt.maxClique}</span></div>
            <div class="card tile"><span class="label">Vertex Cover target (G_IS)</span>
              <span class="value num">|V|−k = ${red.vcTarget}</span>
              <span class="note">${enc.numConflictUndirected} conflict edges · min τ = ${opt.minVertexCover}</span></div>
            <div class="card tile"><span class="label">Bit-length blowup</span>
              <span class="value num">${(enc.cliqueLen / Math.max(1, enc.cnfLen)).toFixed(1)}×</span>
              <span class="note">${enc.cnfLen} b → ${enc.cliqueLen} b (Clique) / ${enc.vcLen} b (VC)</span></div>
          </div>

          ${statusBanner}

          <div class="explorer" style="margin-top:12px">
            <div class="card">
              <div class="card-head">
                <div class="seg" role="group" aria-label="Graph view">
                  <button type="button" data-gview="clique" aria-pressed="${state.graphView === "clique"}">Clique graph <code>G_IS.compl</code></button>
                  <button type="button" data-gview="conflict" aria-pressed="${state.graphView === "conflict"}">Conflict / Vertex Cover <code>G_IS</code></button>
                </div>
                <span class="small muted">Click any vertex to pick clique manually</span>
              </div>
              ${renderSVG(red, check)}
              <div class="legend small">
                ${state.graphView === "clique"
                  ? `<span><span class="key" style="background:var(--node-clique-bg)"></span>Chosen clique S (${check.selected.length}/${red.k})</span>
                     <span><span class="key" style="background:var(--line)"></span>Compatible pair (¬Conflict)</span>
                     <span><span class="key" style="background:var(--node-bad-bg)"></span>Conflict (missing edge)</span>`
                  : `<span><span class="key" style="background:var(--node-indep-bg)"></span>Independent set S (${check.selected.length}/${red.k})</span>
                     <span><span class="key" style="background:var(--s4)"></span>Vertex cover V\\S (${check.cover.length}/${red.vcTarget})</span>
                     <span><span class="key" style="background:var(--s2)"></span>xᵢ / ¬xᵢ edge (dashed)</span>`}
              </div>
            </div>

            <div class="card">
              <h3>Bidirectional Witness Mapper</h3>
              <p class="small muted">In <code>CslibFrontier</code>, ${apiLink("CslibFrontier/Computability/Complexity/Problems/IndependentSet", "Cslib.Complexity.SAT.toIndependentSet", "SAT.toIndependentSet")} maps literal occurrence <code>(clause i, pos j)</code> to vertex <code>Nat.pair i j</code> with conflict edges (same clause or <code>x</code> vs <code>¬x</code>); ${apiLink("CslibFrontier/Computability/Complexity/Problems/Clique", "Cslib.Complexity.independentSetToClique", "independentSetToClique")} complements the graph to get Karp's <code>k</code>-Clique gadget, and ${apiLink("CslibFrontier/Computability/Complexity/Problems/VertexCover", "Cslib.Complexity.IndependentSet.toVertexCover", "IndependentSet.toVertexCover")} maps target <code>k</code> to <code>|V| − k</code>.</p>
              <div class="section-title">1. Boolean assignment σ (${state.mode === "assignment" ? "forward: σ ↦ clique" : "extracted from clique S"})</div>
              <div class="chips">${varBtns || `<span class="muted small">No variables</span>`}</div>
              <div class="btn-row" style="margin-top:8px">
                ${opt.satisfiable ? `<button class="chip" type="button" id="red-best-sat">Load satisfying σ</button>` : `<button class="chip" type="button" id="red-best-sat">Load max-SAT σ (${opt.maxClique}/${red.k})</button>`}
                <button class="chip" type="button" id="red-clear-sel">Clear clique S</button>
              </div>
              <div class="section-title">2. Clause satisfaction (${activeSatCount}/${red.k})</div>
              <div class="chips">${clauseChips}</div>
              <div class="section-title">3. Formalized vertex identifiers (<code>Nat.pair clause pos</code>)</div>
              <div class="small mono code-box">${esc(check.selected.length
                ? "S = {" + check.selected.map((i) => {
                  const o = red.occs[i];
                  return `${o.vertex}↦C${o.clause + 1}:${formatLit(o.lit)}`;
                }).join(", ") + "}"
                : "S = ∅ (click vertices on the graph to add)")}</div>
              <p class="small muted" style="margin:8px 0 0">Soundness extraction (${apiLink("CslibFrontier/Computability/Complexity/Problems/IndependentSet", "Cslib.Complexity.SAT.exists_card_add_countUnsat_le", "exists_card_add_countUnsat_le")}): sets <code>σ(x) := true</code> iff a positive occurrence of <code>x</code> is in <code>S</code>. No negative occurrence of <code>x</code> can also lie in <code>S</code> when <code>S</code> is conflict-free.</p>
            </div>
          </div>

          <div class="card" style="margin-top:16px">
            <div class="card-head">
              <h3>Bit-Level Multi-Tape TM Encoding Inspector (<code>Turing.MultiTapeTM</code>)</h3>
              <span class="small">${apiLink("CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Pair", "Turing.MultiTapeTM.encPair", "encPair")} · ${apiLink("CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/List", "Turing.MultiTapeTM.encList_cons", "encList_cons")} · ${apiLink("CslibFrontier/Computability/Complexity/Problems/Clique", "Cslib.Complexity.encCliqueInstance", "encCliqueInstance")}</span>
            </div>
            <p class="small"><code>encNat n</code> writes <code>n</code> in LSB-first binary (<code>encNat 0 = []</code>); <code>frame w</code> prefixes every bit with <code>1</code> and appends terminator <code>0</code> (length <code>2|w| + 1</code>); <code>enc_structure</code> frames every field except the last. Because <code>|V| ≤ |encCNF φ|</code> and <code>|E| ≤ |V|(|V| − 1)</code>, output size satisfies the polynomial bound <code>O(|encCNF φ|² log |encCNF φ|)</code> (here <code>${enc.cnfLen}</code> bits → <code>${enc.cliqueLen}</code> bits).</p>
            <div class="table-scroll"><table class="compact">
              <thead><tr><th>Instance</th><th>Formalized encoding</th><th class="r">Exact bits</th><th>Prefix on tape</th></tr></thead>
              <tbody>
                <tr><td><code>φ : CNF ℕ</code></td><td><code>encCNF = encList (encList (encPair encNat encBool))</code></td><td class="r num"><b>${enc.cnfLen}</b></td><td class="mono small">${esc(cnfPreview)}</td></tr>
                <tr><td><code>toIndependentSet φ</code></td><td><code>encIndependentSetInstance</code> (framed <code>encGraph</code> ++ <code>encNat k</code>)</td><td class="r num"><b>${enc.indepLen}</b></td><td class="small muted">${red.n} vertices, ${red.indepInst.graph.edges.length} directed conflict pairs, k = ${red.k}</td></tr>
                <tr><td><code>independentSetToClique …</code></td><td><code>encCliqueInstance</code> (framed <code>encGraph</code> ++ <code>encNat k</code>)</td><td class="r num"><b>${enc.cliqueLen}</b></td><td class="small muted">${red.n} vertices, ${red.cliqueInst.graph.edges.length} directed compatibility pairs, k = ${red.k}</td></tr>
                <tr><td><code>toVertexCover …</code></td><td><code>encVertexCoverInstance</code> (framed <code>encGraph</code> ++ <code>encNat (|V|−k)</code>)</td><td class="r num"><b>${enc.vcLen}</b></td><td class="small muted">same conflict graph <code>G_IS</code>, target = ${red.vcTarget} (encoded as <code>[${bitsToString(encNat(red.vcTarget))}]</code>)</td></tr>
              </tbody>
            </table></div>
            <div class="controls" style="margin-top:12px;margin-bottom:6px">
              <span class="small"><b>Atom framing probe</b> (guide example <code>encPair encNat encBool (n, b)</code>):</span>
              <label class="small">n = <input id="red-insp-n" class="num-input mono" type="number" min="0" max="1023" value="${state.inspNat}"></label>
              <button class="chip mono" type="button" id="red-insp-b">b = ${state.inspBool ? "true" : "false"}</button>
              <span class="small muted mono">${esc(pairDemo.lengthFormula)}</span>
            </div>
            <div class="bit-strip">${bitSpans}</div>
            <div class="legend small">
              <span><span class="bit bit-marker">1</span>frame marker</span>
              <span><span class="bit bit-data">b</span>LSB-first <code>encNat</code> bit</span>
              <span><span class="bit bit-term">0</span>frame terminator</span>
              <span><span class="bit bit-tail">b</span>unframed second component <code>encBool</code></span>
            </div>
          </div>
        `;
      }

      container.innerHTML = `
        <div class="lab-intro">
          <div>
            <h2>Karp Reduction &amp; Witness Mapper</h2>
            <p class="sub">Compile any 3-CNF formula live through <code>3SAT → k-Clique ↔ k-IndependentSet → VertexCover</code>,
              map witnesses in both directions, and inspect the exact framed binary Turing-machine tape encoding.</p>
          </div>
          <div class="links">
            ${guideLink("NP-Completeness/", "Guide: NP-Completeness")}
            ${apiLink("CslibFrontier/Computability/Complexity/Problems/ThreeSAT", "Cslib.Complexity.ThreeSAT_npComplete", "ThreeSAT_npComplete")}
            ${apiLink("CslibFrontier/Computability/Complexity/Problems/Clique", "Cslib.Complexity.Clique_npComplete", "Clique_npComplete")}
            ${apiLink("CslibFrontier/Computability/Complexity/Problems/VertexCover", "Cslib.Complexity.VertexCover_npComplete", "VertexCover_npComplete")}
          </div>
        </div>

        <div class="controls"><span class="small muted">Presets:</span><div class="chips">${presetBtns}</div></div>
        <p class="callout small">${esc(state.blurb)}</p>

        <div class="card">
          <div class="card-head">
            <label for="red-formula"><strong>3-CNF Formula</strong> <span class="muted small">(use <code>(x1 ∨ ¬x2 ∨ x3) ∧ …</code>, ASCII <code>(x1 | ~x2) &amp; …</code>, or DIMACS <code>1 -2 3 0</code>)</span></label>
            <div class="btn-row">
              <button class="chip" type="button" id="red-copy-lean">Copy Lean snippet</button>
              <a class="chip" href="${esc(leanWebUrl(snippets.reductions))}" target="_blank" rel="noopener">Open excerpt in Lean 4 Web ↗</a>
            </div>
          </div>
          <input id="red-formula" class="code-input mono" type="text" value="${esc(state.formulaText)}" spellcheck="false">
        </div>

        ${bodyHtml}
      `;

      container.querySelectorAll("[data-preset]").forEach((b) => {
        b.onclick = () => {
          const p = PRESETS.find((x) => x.id === b.dataset.preset) || PRESETS[0];
          initForFormula(p.formula, p.blurb, p.id);
          setPresetHash("reductions", p.id);
          render();
        };
      });
      const finp = container.querySelector("#red-formula");
      finp.oninput = () => {
        state.formulaText = finp.value;
        if (formulaTimer !== null) clearTimeout(formulaTimer);
        formulaTimer = setTimeout(() => {
          formulaTimer = null;
          const pos = finp.selectionStart;
          try {
            const p = parseFormula(state.formulaText);
            const r = compileReduction(p);
            state.sigma = analyzeOptimum(r).bestSigma;
            state.mode = "assignment";
          } catch (_e) { /* ignore */ }
          render();
          const next = container.querySelector("#red-formula");
          if (next && !container.hidden) { next.focus(); next.setSelectionRange(pos, pos); }
        }, 280);
      };
      container.querySelectorAll("[data-gview]").forEach((b) => {
        b.onclick = () => { state.graphView = b.dataset.gview; render(); };
      });
      container.querySelectorAll("[data-var]").forEach((b) => {
        b.onclick = () => {
          const v = Number(b.dataset.var);
          if (state.mode === "manual" && check) state.sigma = { ...check.extractedAssignment };
          state.sigma[v] = !state.sigma[v];
          state.mode = "assignment";
          render();
        };
      });
      container.querySelectorAll("[data-vidx]").forEach((g) => {
        const toggle = () => {
          const idx = Number(g.dataset.vidx);
          state.mode = "manual";
          const s = new Set(state.selected);
          if (s.has(idx)) s.delete(idx); else s.add(idx);
          state.selected = Array.from(s);
          render();
        };
        g.onclick = toggle;
        g.onkeydown = (ev) => { if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); toggle(); } };
      });
      const bestBtn = container.querySelector("#red-best-sat");
      if (bestBtn && opt) {
        bestBtn.onclick = () => { state.sigma = { ...opt.bestSigma }; state.mode = "assignment"; render(); };
      }
      const clrBtn = container.querySelector("#red-clear-sel");
      if (clrBtn) {
        clrBtn.onclick = () => { state.selected = []; state.mode = "manual"; render(); };
      }
      const inspN = container.querySelector("#red-insp-n");
      if (inspN) {
        inspN.onchange = () => {
          const v = Math.max(0, Math.min(1023, Math.floor(Number(inspN.value) || 0)));
          state.inspNat = v;
          render();
        };
      }
      const inspB = container.querySelector("#red-insp-b");
      if (inspB) inspB.onclick = () => { state.inspBool = !state.inspBool; render(); };
      const copyBtn = container.querySelector("#red-copy-lean");
      if (copyBtn) copyBtn.onclick = () => copyText(copyBtn, snippets.reductions, "Copied Lean snippet!");
    }

    return {
      render,
      selectPreset(id) {
        if (id && PRESETS.some((p) => p.id === id)) {
          const p = PRESETS.find((x) => x.id === id);
          initForFormula(p.formula, p.blurb, p.id);
        }
        render();
      },
      presets: PRESETS,
    };
  }

  const exported = {
    natPair, natUnpair, encBool, encNat, frame, unframe, encPair, encList,
    encLit, encClause, encCNF, encGraph, encSizedGraph, encGraphLen, encSizedGraphLen,
    bitsToString, explainEncPairNatBool,
    evalLit, evalClause, evalCNF, cnfVars, isThreeCNF, parseFormula, formatLit,
    occurrences, occConflict, graphCompl, compileReduction,
    witnessFromAssignment, verifySelection, analyzeOptimum, PRESETS, mount,
  };

  if (typeof module !== "undefined" && module.exports) module.exports = exported;
  root.PlaygroundReductions = exported;
})(typeof globalThis !== "undefined" ? globalThis : this);
