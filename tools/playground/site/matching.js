// Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Samuel Schlesinger
//
// Gale–Shapley Deferred Acceptance & Stability Certificate Stepper.
// Mirrors CslibFrontier/Algorithms/Lean/StableMatching/{Basic,DeferredAcceptance,ManyToOne}.lean,
// with cross-links to guide/CslibFrontierGuide/Matching.lean (Graph.maximumMatching).
"use strict";

(function (root) {
  // ---- Market instance & validation (Cslib.Algorithms.Lean.StableMatching.Instance) ----------
  function isPermutation(arr, n) {
    if (!Array.isArray(arr) || arr.length !== n) return false;
    const seen = new Uint8Array(n);
    for (const v of arr) {
      if (!Number.isInteger(v) || v < 0 || v >= n || seen[v]) return false;
      seen[v] = 1;
    }
    return true;
  }

  function validateInstance(inst) {
    const n = inst.n;
    if (!Number.isInteger(n) || n < 1 || n > 6) {
      throw new Error("Market size n must be between 1 and 6");
    }
    if (inst.propPref.length !== n || inst.recvPref.length !== n) {
      throw new Error(`Expected ${n} proposer lists and ${n} receiver lists`);
    }
    inst.propPref.forEach((row, p) => {
      if (!isPermutation(row, n)) {
        throw new Error(`Proposer ${p}'s list must be a permutation of 0..${n - 1}`);
      }
    });
    inst.recvPref.forEach((row, r) => {
      if (!isPermutation(row, n)) {
        throw new Error(`Receiver ${r}'s list must be a permutation of 0..${n - 1}`);
      }
    });
    return inst;
  }

  // Inverse permutation lookups (`Instance.propRank`, `Instance.recvRank`, 0 = favourite).
  function propRank(inst, p, r) {
    return inst.propPref[p].indexOf(r);
  }
  function recvRank(inst, r, p) {
    return inst.recvPref[r].indexOf(p);
  }
  const propPrefers = (inst, p, r1, r2) => propRank(inst, p, r1) < propRank(inst, p, r2);
  const recvPrefers = (inst, r, p1, p2) => recvRank(inst, r, p1) < recvRank(inst, r, p2);

  function swapInstance(inst) {
    return {
      n: inst.n,
      propPref: inst.recvPref.map((r) => r.slice()),
      recvPref: inst.propPref.map((p) => p.slice()),
      propNames: inst.recvNames ? inst.recvNames.slice() : null,
      recvNames: inst.propNames ? inst.propNames.slice() : null,
    };
  }

  function invertPerm(mu) {
    const inv = new Array(mu.length);
    for (let i = 0; i < mu.length; i++) inv[mu[i]] = i;
    return inv;
  }

  // ---- Blocking pairs & stability (`Instance.IsBlockingPair`, `Instance.IsStable`) -----------
  function inspectAllPairs(inst, mu) {
    const { n } = inst;
    const inv = invertPerm(mu);
    const grid = [];
    const blocking = [];
    for (let p = 0; p < n; p++) {
      const row = [];
      for (let r = 0; r < n; r++) {
        const matched = mu[p] === r;
        const pLikesMore = propPrefers(inst, p, r, mu[p]);
        const rLikesMore = recvPrefers(inst, r, p, inv[r]);
        const isBlocking = pLikesMore && rLikesMore;
        const cell = {
          p, r, matched, pLikesMore, rLikesMore, isBlocking,
          pRank: propRank(inst, p, r), pCurRank: propRank(inst, p, mu[p]),
          rRank: recvRank(inst, r, p), rCurRank: recvRank(inst, r, inv[r]),
        };
        row.push(cell);
        if (isBlocking) blocking.push(cell);
      }
      grid.push(row);
    }
    return { isStable: blocking.length === 0, blocking, grid };
  }

  // ---- Exact Iterative Deferred Acceptance (`DeferredAcceptance.lean`) -----------------------
  // `state[p]` = number of receivers that have turned proposer `p` down so far.
  function target(inst, state, p) {
    return inst.propPref[p][Math.min(state[p], inst.n - 1)];
  }

  function findOutranker(inst, state, p) {
    const r = target(inst, state, p);
    let bestQ = -1;
    for (let q = 0; q < inst.n; q++) {
      if (target(inst, state, q) === r && recvPrefers(inst, r, q, p)) {
        if (bestQ < 0 || recvPrefers(inst, r, q, bestQ)) bestQ = q;
      }
    }
    return bestQ >= 0 ? { receiver: r, winner: bestQ } : null;
  }

  // Exact `Instance.Inv s`: lt, rejected, and last_unique.
  function checkInvariant(inst, state) {
    const { n } = inst;
    const ltOk = state.every((sp) => sp < n);
    let rejectedOk = true;
    for (let p = 0; p < n && rejectedOk; p++) {
      for (let k = 0; k < Math.min(state[p], n); k++) {
        const r = inst.propPref[p][k];
        let witness = false;
        for (let q = 0; q < n; q++) {
          if (target(inst, state, q) === r && recvPrefers(inst, r, q, p)) { witness = true; break; }
        }
        if (!witness) { rejectedOk = false; break; }
      }
    }
    const atLast = [];
    state.forEach((sp, p) => { if (sp + 1 === n) atLast.push(p); });
    const lastUniqueOk = atLast.length <= 1;
    return { holds: ltOk && rejectedOk && lastUniqueOk, ltOk, rejectedOk, lastUniqueOk, atLast };
  }

  // Exact `Instance.step`: turns down the FIRST outranked proposer in index order `List.finRange n`.
  function step(inst, state) {
    for (let p = 0; p < inst.n; p++) {
      const out = findOutranker(inst, state, p);
      if (out) {
        const next = state.slice();
        next[p] = state[p] + 1;
        return {
          fixed: false,
          rejectedProposer: p,
          receiver: out.receiver,
          preferredProposer: out.winner,
          nextTarget: target(inst, next, p),
          nextState: next,
        };
      }
    }
    return { fixed: true, nextState: state.slice() };
  }

  function runDeferredAcceptance(inst) {
    validateInstance(inst);
    const { n } = inst;
    const maxRejections = (n - 1) * (n - 1);
    const maxProposals = n * n - n + 1;
    let cur = new Array(n).fill(0);
    const frames = [];

    for (let k = 0; k <= maxRejections; k++) {
      const s = step(inst, cur);
      const targets = Array.from({ length: n }, (_, p) => target(inst, cur, p));
      const inv = checkInvariant(inst, cur);
      const rejectionsSoFar = cur.reduce((a, b) => a + b, 0);
      frames.push({
        stepIndex: k,
        state: cur.slice(),
        targets,
        rejectionsSoFar,
        proposalsSoFar: rejectionsSoFar + n,
        inv,
        nextAction: s.fixed ? null : {
          rejectedProposer: s.rejectedProposer,
          receiver: s.receiver,
          preferredProposer: s.preferredProposer,
          nextTarget: s.nextTarget,
        },
        isFinal: s.fixed,
      });
      if (s.fixed) break;
      cur = s.nextState;
    }

    const last = frames[frames.length - 1];
    const matching = last.targets.slice();
    return {
      matching,
      finalState: last.state.slice(),
      rejections: last.rejectionsSoFar,
      maxRejections,
      proposals: last.proposalsSoFar,
      maxProposals,
      frames,
      stability: inspectAllPairs(inst, matching),
    };
  }

  function receiverDeferredAcceptance(inst) {
    const sw = runDeferredAcceptance(swapInstance(inst));
    const mu = invertPerm(sw.matching);
    return { matching: mu, swapRun: sw, stability: inspectAllPairs(inst, mu) };
  }

  // Enumerate all stable matchings (exact lattice for n <= 6: 6! = 720 permutations).
  function allStableMatchings(inst) {
    const { n } = inst;
    const perm = Array.from({ length: n }, (_, i) => i);
    const used = new Uint8Array(n);
    const out = [];
    function gen(idx) {
      if (idx === n) {
        if (inspectAllPairs(inst, perm).isStable) out.push(perm.slice());
        return;
      }
      for (let v = 0; v < n; v++) {
        if (used[v]) continue;
        used[v] = 1;
        perm[idx] = v;
        gen(idx + 1);
        used[v] = 0;
      }
    }
    gen(0);
    // Sort by sum of proposer ranks (proposer-optimal first, receiver-optimal last).
    out.sort((a, b) => {
      const sa = a.reduce((s, r, p) => s + propRank(inst, p, r), 0);
      const sb = b.reduce((s, r, p) => s + propRank(inst, p, r), 0);
      return sa - sb;
    });
    return out;
  }

  const permEq = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);

  // ---- Presets -------------------------------------------------------------------------------
  const PRESETS = [
    {
      id: "lattice-gap",
      label: "10-matching lattice gap (n=4)",
      inst: {
        n: 4,
        propNames: ["P0", "P1", "P2", "P3"],
        recvNames: ["R0", "R1", "R2", "R3"],
        propPref: [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]],
        recvPref: [[3, 2, 1, 0], [2, 3, 0, 1], [1, 0, 3, 2], [0, 1, 2, 3]],
      },
      blurb: "Proposers and receivers have completely opposing preferences, yielding a rich lattice of stable matchings! Proposer-proposing DA gives every proposer its #1 choice (and every receiver its #4 choice), while receiver-proposing DA reverses it.",
    },
    {
      id: "gale-shapley-3",
      label: "Classic 3×3 rejection cycle",
      inst: {
        n: 3,
        propNames: ["P0", "P1", "P2"],
        recvNames: ["R0", "R1", "R2"],
        propPref: [[0, 1, 2], [1, 2, 0], [0, 1, 2]],
        recvPref: [[1, 2, 0], [2, 0, 1], [0, 1, 2]],
      },
      blurb: "P0 and P2 both propose to R0 first; R0 prefers P2 and rejects P0, triggering a chain of rejections before converging to μ_P ≠ μ_R.",
    },
    {
      id: "worst-case-proposals",
      label: "Tight n²−n+1 = 13 proposals!",
      inst: {
        n: 4,
        propNames: ["P0", "P1", "P2", "P3"],
        recvNames: ["R0", "R1", "R2", "R3"],
        propPref: [[0, 1, 2, 3], [1, 2, 0, 3], [2, 0, 1, 3], [0, 1, 2, 3]],
        recvPref: [[1, 2, 3, 0], [2, 3, 0, 1], [0, 3, 1, 2], [0, 1, 2, 3]],
      },
      blurb: "Extremal Gusfield–Irving instance making ALL n² − n + 1 = 13 proposals and (n − 1)² = 9 rejections (finalState = [2, 2, 2, 3]) — showing Instance.proposals_le is completely tight! On step 9, P3 reaches its last choice R3, triggering Inv.last_unique and halting.",
    },
    {
      id: "unique-core",
      label: "Unique stable matching (μ_P = μ_R)",
      inst: {
        n: 4,
        propNames: ["P0", "P1", "P2", "P3"],
        recvNames: ["R0", "R1", "R2", "R3"],
        propPref: [[0, 1, 2, 3], [0, 2, 1, 3], [1, 2, 0, 3], [2, 3, 1, 0]],
        recvPref: [[1, 0, 2, 3], [0, 2, 1, 3], [2, 1, 3, 0], [3, 0, 1, 2]],
      },
      blurb: "Even after cascading rejections, proposer-proposing and receiver-proposing DA converge to the exact same unique stable matching. Try swapping any two partners below to watch blocking pairs light up!",
    },
    {
      id: "residency",
      label: "Residents & Hospitals (4×4)",
      inst: {
        n: 4,
        propNames: ["Ann", "Bob", "Cy", "Dan"],
        recvNames: ["Metro", "City", "Valley", "North"],
        propPref: [[0, 1, 2, 3], [0, 2, 1, 3], [1, 0, 3, 2], [1, 2, 0, 3]],
        recvPref: [[2, 1, 0, 3], [0, 3, 2, 1], [0, 1, 3, 2], [3, 2, 1, 0]],
      },
      blurb: "NRMP residency framing (unit quotas): resident-proposing DA yields the unique resident-optimal outcome (strategy-proof for residents, Incentives.lean; general hospital quotas & Roth's Rural Hospitals theorem live in ManyToOne.lean).",
    },
  ];

  // ---- Interactive DOM view ------------------------------------------------------------------
  function parsePrefLine(raw, n, nameMap) {
    const toks = raw.split(/[\s,>≻]+/).filter(Boolean);
    if (toks.length !== n) throw new Error(`Expected ${n} items, got ${toks.length}`);
    const out = toks.map((t) => {
      if (/^\d+$/.test(t)) return Number(t);
      const idx = nameMap.findIndex((nm) => nm.toLowerCase() === t.toLowerCase());
      if (idx >= 0) return idx;
      throw new Error(`Unknown agent '${t}' (use ${nameMap.join(", ")} or 0..${n - 1})`);
    });
    if (!isPermutation(out, n)) throw new Error("Preference list must rank every agent exactly once");
    return out;
  }

  function mount(container, ctx) {
    const { esc, apiLink, guideLink, copyText, leanWebUrl, snippets, setPresetHash } = ctx;
    const pName = (inst, p) => (inst.propNames && inst.propNames[p]) || `P${p}`;
    const rName = (inst, r) => (inst.recvNames && inst.recvNames[r]) || `R${r}`;

    let state = {
      presetId: PRESETS[0].id,
      inst: cloneInst(PRESETS[0].inst),
      blurb: PRESETS[0].blurb,
      proposingSide: "proposer", // "proposer" | "receiver"
      frameIdx: 999,
      customMu: null, // non-null when user inspects/swaps a custom matching
      swapFirst: null,
      prefError: null,
    };

    function cloneInst(inst) {
      return {
        n: inst.n,
        propNames: inst.propNames ? inst.propNames.slice() : null,
        recvNames: inst.recvNames ? inst.recvNames.slice() : null,
        propPref: inst.propPref.map((r) => r.slice()),
        recvPref: inst.recvPref.map((r) => r.slice()),
      };
    }

    function loadPreset(id) {
      const p = PRESETS.find((x) => x.id === id) || PRESETS[0];
      state.presetId = p.id;
      state.inst = cloneInst(p.inst);
      state.blurb = p.blurb;
      state.proposingSide = "proposer";
      state.frameIdx = 999;
      state.customMu = null;
      state.swapFirst = null;
      state.prefError = null;
    }

    function renderBipartiteSVG(inst, frame, activeMu, pairCheck, isStepping, allowSwap) {
      const { n } = inst;
      const W = 460, H = Math.max(210, n * 58 + 30);
      const lx = 104, rx = W - 104;
      const yOf = (i) => 30 + (i * (H - 60)) / Math.max(1, n - 1);

      let svg = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Bipartite matching and proposals">`;

      if (isStepping && !state.customMu) {
        // Draw prior rejections as faint dotted lines
        for (let p = 0; p < n; p++) {
          for (let k = 0; k < frame.state[p]; k++) {
            const r = inst.propPref[p][k];
            svg += `<line x1="${lx + 18}" y1="${yOf(p)}" x2="${rx - 18}" y2="${yOf(r)}" stroke="var(--line)" stroke-width="1" stroke-dasharray="2 3"/>`;
          }
        }
        // Draw current proposals; highlight the proposer about to be turned down
        const rejP = frame.nextAction ? frame.nextAction.rejectedProposer : -1;
        const winP = frame.nextAction ? frame.nextAction.preferredProposer : -1;
        for (let p = 0; p < n; p++) {
          const r = frame.targets[p];
          const color = p === rejP ? "var(--critical)" : (frame.isFinal || p === winP ? "var(--s3)" : "var(--s1)");
          const dash = p === rejP ? "6 3" : "none";
          svg += `<line x1="${lx + 18}" y1="${yOf(p)}" x2="${rx - 18}" y2="${yOf(r)}" stroke="${color}" stroke-width="${p === rejP ? 2.6 : 2.3}" stroke-dasharray="${dash}"/>`;
        }
      } else {
        // Draw active matching + any blocking pairs in bold dashed red!
        for (let p = 0; p < n; p++) {
          const r = activeMu[p];
          svg += `<line x1="${lx + 18}" y1="${yOf(p)}" x2="${rx - 18}" y2="${yOf(r)}" stroke="var(--s1)" stroke-width="2.5"/>`;
        }
        for (const bp of pairCheck.blocking) {
          svg += `<line x1="${lx + 18}" y1="${yOf(bp.p)}" x2="${rx - 18}" y2="${yOf(bp.r)}" stroke="var(--critical)" stroke-width="2.6" stroke-dasharray="5 3"/>`;
        }
      }

      for (let i = 0; i < n; i++) {
        const y = yOf(i);
        const isSwapSel = allowSwap && state.swapFirst === i;
        if (allowSwap) {
          svg += `<g class="svg-node" tabindex="0" role="button" data-swap-p="${i}" aria-label="Click two proposers to swap their partners: ${esc(pName(inst, i))}">` +
            `<rect x="${lx - 58}" y="${y - 14}" width="76" height="28" rx="7" fill="${isSwapSel ? "var(--s4)" : "var(--raised)"}" stroke="${isSwapSel ? "var(--ink)" : "var(--axis)"}" stroke-width="1.6"/>` +
            `<text x="${lx - 20}" y="${y + 4}" text-anchor="middle" font-size="12" font-weight="600" fill="${isSwapSel ? "#0b0b0b" : "var(--ink)"}">${esc(pName(inst, i))}</text></g>`;
        } else {
          svg += `<rect x="${lx - 58}" y="${y - 14}" width="76" height="28" rx="7" fill="var(--raised)" stroke="var(--axis)" stroke-width="1.6"/>` +
            `<text x="${lx - 20}" y="${y + 4}" text-anchor="middle" font-size="12" font-weight="600" fill="var(--ink)">${esc(pName(inst, i))}</text>`;
        }
        svg += `<rect x="${rx - 18}" y="${y - 14}" width="76" height="28" rx="7" fill="var(--raised)" stroke="var(--axis)" stroke-width="1.6"/>` +
          `<text x="${rx + 20}" y="${y + 4}" text-anchor="middle" font-size="12" font-weight="600" fill="var(--ink)">${esc(rName(inst, i))}</text>`;
      }
      svg += `</svg>`;
      return svg;
    }

    function render() {
      const inst = state.inst;
      const { n } = inst;
      const propRun = runDeferredAcceptance(inst);
      const recvRun = receiverDeferredAcceptance(inst);
      const activeRun = state.proposingSide === "proposer" ? propRun : recvRun.swapRun;
      const fIdx = Math.max(0, Math.min(activeRun.frames.length - 1, state.frameIdx));
      const frame = activeRun.frames[fIdx];

      const daMu = state.proposingSide === "proposer" ? propRun.matching : recvRun.matching;
      const activeMu = state.customMu || daMu;
      const pairCheck = inspectAllPairs(inst, activeMu);
      const allStable = allStableMatchings(inst);

      // Map frame actors into active proposing orientation
      const displayInst = state.proposingSide === "proposer" ? inst : swapInstance(inst);
      const formatStepSentence = (fr, idx) => (fr.isFinal
        ? `<span class="badge badge-good">✓ Fixed point (step ${idx})</span> No proposer is outranked (<code>I.step s = s</code>); total proposals = <b>${fr.proposalsSoFar}</b> ≤ <code>n² − n + 1 = ${activeRun.maxProposals}</code>.`
        : `<span class="badge badge-warn">Step ${idx} → ${idx + 1}</span> <b>${esc(rName(displayInst, fr.nextAction.receiver))}</b> prefers <b>${esc(pName(displayInst, fr.nextAction.preferredProposer))}</b> ≻ <b>${esc(pName(displayInst, fr.nextAction.rejectedProposer))}</b>, turning down <b>${esc(pName(displayInst, fr.nextAction.rejectedProposer))}</b> (advances to choice #${fr.state[fr.nextAction.rejectedProposer] + 2}: <b>${esc(rName(displayInst, fr.nextAction.nextTarget))}</b>).`);
      const stepSentence = formatStepSentence(frame, fIdx);

      // n x n blocking-pair matrix
      const matHead = Array.from({ length: n }, (_, r) => `<th class="mono small">${esc(rName(inst, r))}</th>`).join("");
      const matBody = pairCheck.grid.map((row, p) => {
        const tds = row.map((c) => {
          let cls = "bp-ok", sym = "·";
          let tip = `${pName(inst, c.p)} ranks ${rName(inst, c.r)} #${c.pRank + 1}; ${rName(inst, c.r)} ranks ${pName(inst, c.p)} #${c.rRank + 1}`;
          if (c.matched) { cls = "bp-match"; sym = "★"; tip += " (MATCHED)"; }
          else if (c.isBlocking) { cls = "bp-block"; sym = "✗ BLOCK"; tip += " — BOTH strictly prefer each other to current partners!"; }
          else if (c.pLikesMore) { sym = "p↑"; tip += ` (${pName(inst, c.p)} prefers, but ${rName(inst, c.r)} prefers current partner)`; }
          else if (c.rLikesMore) { sym = "r↑"; tip += ` (${rName(inst, c.r)} prefers, but ${pName(inst, c.p)} prefers current partner)`; }
          return `<td class="mono small ${cls}" title="${esc(tip)}"><div><b>${sym}</b></div><div class="muted" style="font-size:10.5px">#${c.pRank + 1},#${c.rRank + 1}</div></td>`;
        }).join("");
        return `<tr><th scope="row" class="mono small">${esc(pName(inst, p))}</th>${tds}</tr>`;
      }).join("");

      // Preference editors
      const pNames = Array.from({ length: n }, (_, i) => pName(inst, i));
      const rNames = Array.from({ length: n }, (_, i) => rName(inst, i));
      const propRows = inst.propPref.map((row, p) =>
        `<div class="pref-row"><span class="mono small pref-lbl">${esc(pNames[p])}:</span>` +
        `<input class="cell-input mono" data-pref-side="p" data-pref-i="${p}" aria-label="Preference list for ${esc(pNames[p])}" value="${esc(row.map((r) => rNames[r]).join(" > "))}"></div>`
      ).join("");
      const recvRows = inst.recvPref.map((row, r) =>
        `<div class="pref-row"><span class="mono small pref-lbl">${esc(rNames[r])}:</span>` +
        `<input class="cell-input mono" data-pref-side="r" data-pref-i="${r}" aria-label="Preference list for ${esc(rNames[r])}" value="${esc(row.map((p) => pNames[p]).join(" > "))}"></div>`
      ).join("");

      // Lattice of all stable matchings
      const latticeRows = allStable.map((mu, idx) => {
        const isPO = permEq(mu, propRun.matching);
        const isRO = permEq(mu, recvRun.matching);
        const isCur = permEq(mu, activeMu);
        const pSum = mu.reduce((s, r, p) => s + propRank(inst, p, r) + 1, 0);
        const inv = invertPerm(mu);
        const rSum = inv.reduce((s, p, r) => s + recvRank(inst, r, p) + 1, 0);
        const tags = [isPO ? "μ_P proposer-opt" : "", isRO ? "μ_R receiver-opt" : ""].filter(Boolean).join(" & ");
        const pairs = mu.map((r, p) => `${pNames[p]}–${rNames[r]}`).join(", ");
        return `<tr aria-selected="${isCur}" data-load-mu="${idx}"><td class="mono small">${esc(pairs)}</td>` +
          `<td class="r num">${(pSum / n).toFixed(2)}</td><td class="r num">${(rSum / n).toFixed(2)}</td>` +
          `<td class="small">${tags ? `<span class="badge badge-good">${esc(tags)}</span>` : `<span class="muted">intermediate stable</span>`}</td></tr>`;
      }).join("");

      const presetBtns = PRESETS.map((p) =>
        `<button class="chip" type="button" data-preset="${esc(p.id)}" aria-pressed="${p.id === state.presetId}">${esc(p.label)}</button>`
      ).join("");

      container.innerHTML = `
        <div class="lab-intro">
          <div>
            <h2>Gale–Shapley Stable Matching &amp; Blocking-Pair Certificate</h2>
            <p class="sub">Step through iterative deferred acceptance (<code>Instance.step</code>), verify all <code>n²</code> pairs
              for stability, compare proposer- vs. receiver-optimal outcomes across the stable lattice, and swap partners to trigger blocking pairs.</p>
          </div>
          <div class="links">
            ${apiLink("CslibFrontier/Algorithms/Lean/StableMatching/DeferredAcceptance", "Cslib.Algorithms.Lean.StableMatching.Instance.isStable_deferredAcceptance", "isStable_deferredAcceptance")}
            ${apiLink("CslibFrontier/Algorithms/Lean/StableMatching/DeferredAcceptance", "Cslib.Algorithms.Lean.StableMatching.Instance.isProposerOptimal_deferredAcceptance", "isProposerOptimal")}
            ${apiLink("CslibFrontier/Algorithms/Lean/StableMatching/ManyToOne", "Cslib.Algorithms.Lean.StableMatching.ManyToOneInstance.residents_eq_of_card_lt_quota", "Rural Hospitals")}
            ${guideLink("Unweighted-Graph-Matching/", "Guide: Graph Matching")}
          </div>
        </div>

        <div class="controls"><span class="small muted">Presets:</span><div class="chips">${presetBtns}</div></div>
        <p class="callout small">${esc(state.blurb)}</p>

        <div class="tiles" style="margin:12px 0">
          <div class="card tile"><span class="label">Blocking Pairs (of ${n * n})</span>
            <span class="value num" style="color:${pairCheck.isStable ? "var(--good)" : "var(--critical)"}">${pairCheck.blocking.length}</span>
            <span class="note">${pairCheck.isStable ? "✓ IsStable holds" : `✗ ${esc(pName(inst, pairCheck.blocking[0].p))} &amp; ${esc(rName(inst, pairCheck.blocking[0].r))} block!`}</span></div>
          <div class="card tile"><span class="label">Proposals / Bound</span>
            <span class="value num">${activeRun.proposals} / ${activeRun.maxProposals}</span>
            <span class="note"><code>proposals_le</code>: n²−n+1 = ${activeRun.maxProposals}</span></div>
          <div class="card tile"><span class="label">Rejections / Bound</span>
            <span class="value num">${activeRun.rejections} / ${activeRun.maxRejections}</span>
            <span class="note"><code>sum_le</code>: (n−1)² = ${activeRun.maxRejections}</span></div>
          <div class="card tile"><span class="label">Stable Lattice Size</span>
            <span class="value num">${allStable.length}</span>
            <span class="note">${permEq(propRun.matching, recvRun.matching) ? "unique (μ_P = μ_R)" : "μ_P ≠ μ_R (side gap!)"}</span></div>
        </div>

        <div class="explorer">
          <div class="card">
            <div class="card-head">
              <div class="seg" role="group" aria-label="Proposing side">
                <button type="button" data-side="proposer" aria-pressed="${state.proposingSide === "proposer" && !state.customMu}">Proposer-proposing</button>
                <button type="button" data-side="receiver" aria-pressed="${state.proposingSide === "receiver" && !state.customMu}">Receiver-proposing</button>
              </div>
              <span class="small"><code>Inv s</code>: <span id="gs-inv-badge" class="badge badge-good">${frame.inv.holds ? "✓ holds" : "✗"}</span></span>
            </div>
            <div class="controls" style="margin-top:8px">
              <button class="chip" type="button" id="gs-first" ${fIdx === 0 && !state.customMu ? "disabled" : ""}>⏮ 0</button>
              <button class="chip" type="button" id="gs-prev" ${fIdx === 0 && !state.customMu ? "disabled" : ""}>← Back</button>
              <input id="gs-slider" type="range" min="0" max="${activeRun.frames.length - 1}" value="${fIdx}" style="flex:1;min-width:100px" aria-label="Rejection step">
              <button class="chip" type="button" id="gs-next" ${fIdx >= activeRun.frames.length - 1 && !state.customMu ? "disabled" : ""}>Step →</button>
              <button class="chip" type="button" id="gs-end" ${fIdx >= activeRun.frames.length - 1 && !state.customMu ? "disabled" : ""}>Final ⏭</button>
            </div>
            <p id="gs-step-text" class="small" style="margin:0 0 8px">${state.customMu
              ? `<span class="badge badge-info">Manual perturbation</span> Inspecting custom bijection <code>[${esc(activeMu.map((r, p) => `${pNames[p]}↦${rNames[r]}`).join(", "))}]</code>. Click two proposers or press Reset.`
              : stepSentence}</p>
            <div id="gs-svg-wrap">${!state.customMu && !frame.isFinal
              ? renderBipartiteSVG(displayInst, frame, activeMu, pairCheck, true, state.proposingSide === "proposer")
              : renderBipartiteSVG(inst, frame, activeMu, pairCheck, false, true)}</div>
            <div class="btn-row" style="margin-top:6px">
              <button class="chip" type="button" id="gs-perturb">⚡ Swap ${esc(pNames[0])} &amp; ${esc(pNames[1])}'s partners</button>
              ${state.customMu
                ? `<button class="chip" type="button" id="gs-reset-mu">Restore DA matching</button>`
                : `<span id="gs-swap-note" class="small muted">${state.proposingSide === "proposer" || frame.isFinal
                  ? "Or click any two proposer nodes to swap their partners"
                  : "Jump to Final to click-swap proposer partners"}</span>`}
            </div>
          </div>

          <div class="card">
            <div class="card-head">
              <h3>All <code>${n}×${n}</code> Pairs Certificate (<code>IsBlockingPair</code>)</h3>
              <span class="small">${apiLink("CslibFrontier/Algorithms/Lean/StableMatching/Basic", "Cslib.Algorithms.Lean.StableMatching.Instance.IsBlockingPair", "IsBlockingPair")}</span>
            </div>
            <p class="small muted" style="margin:4px 0 8px">Each cell shows <code>(#proposer's rank of r, #receiver's rank of p)</code>; rank #1 is favourite. A pair blocks iff <em>both</em> prefer each other to their current partner (<b>✗ BLOCK</b>).</p>
            <div class="table-scroll"><table class="compact bp-table">
              <thead><tr><th></th>${matHead}</tr></thead>
              <tbody>${matBody}</tbody>
            </table></div>
            ${pairCheck.blocking.length > 0
              ? `<div class="callout callout-bad small" style="margin-top:8px"><b>Unstable!</b> ${pairCheck.blocking.map((b) =>
                `<b>(${esc(pNames[b.p])}, ${esc(rNames[b.r])})</b>: ${esc(pNames[b.p])} ranks ${esc(rNames[b.r])} #${b.pRank + 1} &lt; current #${b.pCurRank + 1}, and ${esc(rNames[b.r])} ranks ${esc(pNames[b.p])} #${b.rRank + 1} &lt; current #${b.rCurRank + 1}`
              ).join("; ")}.</div>`
              : `<div class="callout callout-good small" style="margin-top:8px"><b>Certified stable:</b> 0 of ${n * n} pairs satisfy <code>IsBlockingPair μ p r</code>.</div>`}

            <div class="section-title">Complete Stable Matching Lattice (${allStable.length} of ${factorial(n)} bijections)</div>
            <div class="table-scroll"><table class="compact">
              <thead><tr><th>Matching (click to inspect)</th><th class="r">Avg P rank</th><th class="r">Avg R rank</th><th>Optimality</th></tr></thead>
              <tbody>${latticeRows}</tbody>
            </table></div>
          </div>
        </div>

        <div class="card" style="margin-top:16px">
          <div class="card-head">
            <h3>Edit Strict Preference Lists <span class="muted small">(most preferred first, separated by <code>&gt;</code> or commas)</span></h3>
            <div class="btn-row">
              <button class="chip" type="button" id="gs-copy-lean">Copy Lean <code>decide</code></button>
              <a class="chip" href="${esc(leanWebUrl(snippets.matching))}" target="_blank" rel="noopener">Open excerpt in Lean 4 Web ↗</a>
            </div>
          </div>
          ${state.prefError ? `<div class="callout callout-bad small" style="margin:8px 0">${esc(state.prefError)}</div>` : ""}
          <div class="grid-2" style="margin-top:8px">
            <div><div class="small muted" style="margin-bottom:4px"><b>Proposers</b> (<code>I.propPref</code>)</div>${propRows}</div>
            <div><div class="small muted" style="margin-bottom:4px"><b>Receivers</b> (<code>I.recvPref</code>)</div>${recvRows}</div>
          </div>
          <p class="small muted" style="margin:10px 0 0">Related formalization: for general (non-bipartite) unweighted maximum and perfect graph matching with verified multi-tape Turing machine polynomial-time bounds (<code>Graph.maximumMatching</code>, <code>perfectMatchingProblem_mem_P</code>), see ${guideLink("Unweighted-Graph-Matching/", "Guide: Unweighted Graph Matching")} and ${apiLink("CslibFrontier/Computability/Complexity/Problems/Graph/Matching/Endpoint", "Cslib.Complexity.Graph.perfectMatchingProblem_mem_P", "perfectMatchingProblem_mem_P")}.</p>
        </div>
      `;

      container.querySelectorAll("[data-preset]").forEach((b) => {
        b.onclick = () => {
          loadPreset(b.dataset.preset);
          setPresetHash("matching", state.presetId);
          render();
        };
      });
      container.querySelectorAll("[data-side]").forEach((b) => {
        b.onclick = () => {
          state.proposingSide = b.dataset.side;
          state.customMu = null;
          state.swapFirst = null;
          state.frameIdx = 999;
          render();
        };
      });
      let curFrameIdx = fIdx;
      const bind = (sel, fn) => { const el = container.querySelector(sel); if (el) el.onclick = fn; };
      bind("#gs-first", () => { state.customMu = null; state.frameIdx = 0; render(); });
      bind("#gs-prev", () => { state.customMu = null; state.frameIdx = Math.max(0, curFrameIdx - 1); render(); });
      bind("#gs-next", () => { state.customMu = null; state.frameIdx = Math.min(activeRun.frames.length - 1, curFrameIdx + 1); render(); });
      bind("#gs-end", () => { state.customMu = null; state.frameIdx = activeRun.frames.length - 1; render(); });
      const bindSwapNodes = (scope, baseMu) => {
        if (!scope || !scope.querySelectorAll) return;
        scope.querySelectorAll("[data-swap-p]").forEach((g) => {
          const act = () => {
            const p = Number(g.dataset.swapP);
            if (state.swapFirst === null) {
              state.swapFirst = p;
            } else if (state.swapFirst === p) {
              state.swapFirst = null;
            } else {
              const next = baseMu.slice();
              const a = state.swapFirst;
              const tmp = next[a]; next[a] = next[p]; next[p] = tmp;
              state.customMu = next;
              state.swapFirst = null;
            }
            render();
          };
          g.onclick = act;
          g.onkeydown = (ev) => { if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); act(); } };
        });
      };

      const sl = container.querySelector("#gs-slider");
      if (sl) {
        sl.oninput = () => {
          const wasCustom = state.customMu !== null;
          state.customMu = null;
          const idx = Math.max(0, Math.min(activeRun.frames.length - 1, Number(sl.value)));
          curFrameIdx = idx;
          state.frameIdx = idx;
          if (wasCustom) { render(); return; }
          const fr = activeRun.frames[idx];
          const invEl = container.querySelector("#gs-inv-badge");
          if (invEl) invEl.textContent = fr.inv.holds ? "✓ holds" : "✗";
          const txtEl = container.querySelector("#gs-step-text");
          if (txtEl) txtEl.innerHTML = formatStepSentence(fr, idx);
          const svgEl = container.querySelector("#gs-svg-wrap");
          if (svgEl) {
            svgEl.innerHTML = !fr.isFinal
              ? renderBipartiteSVG(displayInst, fr, daMu, pairCheck, true, state.proposingSide === "proposer")
              : renderBipartiteSVG(inst, fr, daMu, pairCheck, false, true);
            bindSwapNodes(svgEl, daMu);
          }
          const noteEl = container.querySelector("#gs-swap-note");
          if (noteEl) {
            noteEl.textContent = (state.proposingSide === "proposer" || fr.isFinal)
              ? "Or click any two proposer nodes to swap their partners"
              : "Jump to Final to click-swap proposer partners";
          }
          const setDis = (sel, d) => { const el = container.querySelector(sel); if (el) el.disabled = d; };
          setDis("#gs-first", idx === 0);
          setDis("#gs-prev", idx === 0);
          setDis("#gs-next", idx >= activeRun.frames.length - 1);
          setDis("#gs-end", idx >= activeRun.frames.length - 1);
        };
      }

      bind("#gs-perturb", () => {
        const next = activeMu.slice();
        if (n >= 2) { const tmp = next[0]; next[0] = next[1]; next[1] = tmp; }
        state.customMu = next;
        state.swapFirst = null;
        render();
      });
      bind("#gs-reset-mu", () => { state.customMu = null; state.swapFirst = null; render(); });
      bindSwapNodes(container, activeMu);
      container.querySelectorAll("[data-load-mu]").forEach((tr) => {
        tr.onclick = () => {
          const chosen = allStable[Number(tr.dataset.loadMu)];
          if (chosen) { state.customMu = chosen.slice(); state.swapFirst = null; render(); }
        };
      });
      container.querySelectorAll("[data-pref-side]").forEach((inp) => {
        inp.onchange = () => {
          const side = inp.dataset.prefSide, idx = Number(inp.dataset.prefI);
          try {
            const parsed = parsePrefLine(inp.value, n, side === "p" ? rNames : pNames);
            if (side === "p") state.inst.propPref[idx] = parsed;
            else state.inst.recvPref[idx] = parsed;
            state.prefError = null;
            state.customMu = null;
            state.frameIdx = 999;
          } catch (e) {
            state.prefError = e.message;
          }
          render();
        };
      });
      bind("#gs-copy-lean", (ev) => copyText(ev.currentTarget, snippets.matching, "Copied Lean snippet!"));
    }

    return {
      render,
      selectPreset(id) {
        if (id && PRESETS.some((p) => p.id === id)) loadPreset(id);
        render();
      },
      presets: PRESETS,
    };
  }

  function factorial(n) {
    let r = 1;
    for (let i = 2; i <= n; i++) r *= i;
    return r;
  }

  const exported = {
    isPermutation, validateInstance, propRank, recvRank, propPrefers, recvPrefers,
    swapInstance, invertPerm, inspectAllPairs,
    target, findOutranker, checkInvariant, step,
    runDeferredAcceptance, receiverDeferredAcceptance, allStableMatchings, permEq,
    PRESETS, mount,
  };

  if (typeof module !== "undefined" && module.exports) module.exports = exported;
  root.PlaygroundMatching = exported;
})(typeof globalThis !== "undefined" ? globalThis : this);
