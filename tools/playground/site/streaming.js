// Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Samuel Schlesinger
//
// Count-Min Sketch & Stream Join-Size Lab.
// Mirrors CslibFrontier/DataStructure/CountMin/{Basic,Probability,LinearHash}.lean,
// CslibFrontier/Computability/Streaming/{Frequency,JoinSize}.lean, and Streaming guide.
"use strict";

(function (root) {
  const MAX_EVENTS = 400;
  const MAX_EVENT_WEIGHT = 1_000_000_000;
  const MAX_TOKEN_LEN = 128;
  // Proven Mersenne prime M_2203 = 2^2203 - 1 > 2^(16 * (MAX_TOKEN_LEN + 1)) = 2^2064,
  // so every token of length <= 128 embeds injectively into F_P with zero pre-hash collisions.
  const CW_PRIME_BITS = 2203;
  const CW_PRIME = (1n << 2203n) - 1n;

  // ---- Deterministic PRNG (Mulberry32) for reproducible uniform seed sampling ----------------
  function mulberry32U32(seed) {
    let a = seed >>> 0;
    return function () {
      a = (a + 0x6d2b79f5) >>> 0;
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return (t ^ (t >>> 14)) >>> 0;
    };
  }

  // Injective bit-string encoding of any string into finitely supported 16-bit words:
  // `[c_0, c_1, ..., c_{k-1}, 1]`. Appending the sentinel `1` guarantees that zero-extending any
  // two encodings to a common width `n = 16 * (L + 1)` is injective on ALL strings (including
  // "a" vs "98", "01" vs "1", and trailing NUL characters).
  function encodeTokenWords(item) {
    const s = String(item);
    if (s.length > MAX_TOKEN_LEN) {
      throw new RangeError(`Token exceeds ${MAX_TOKEN_LEN}-character sandbox limit`);
    }
    const words = new Uint16Array(s.length + 1);
    for (let i = 0; i < s.length; i++) words[i] = s.charCodeAt(i);
    words[s.length] = 1;
    return words;
  }

  // Matching injective integer encoding `sum_{i<k} c_i * 2^(16 i) + 2^(16 k)` in [1, CW_PRIME - 1].
  function encodeTokenBigInt(item) {
    const s = String(item);
    if (s.length > MAX_TOKEN_LEN) {
      throw new RangeError(`Token exceeds ${MAX_TOKEN_LEN}-character sandbox limit`);
    }
    let acc = 1n;
    for (let i = s.length - 1; i >= 0; i--) {
      acc = (acc << 16n) | BigInt(s.charCodeAt(i));
    }
    return acc;
  }

  function sampleUniformModMersenne(nextU32, minVal) {
    const fullWords = Math.floor(CW_PRIME_BITS / 32);
    const remBits = CW_PRIME_BITS % 32;
    const remMask = (1 << remBits) - 1;
    while (true) {
      let x = BigInt(nextU32() & remMask);
      for (let i = 0; i < fullWords; i++) {
        x = (x << 32n) | BigInt(nextU32());
      }
      if (x >= minVal && x < CW_PRIME) return x;
    }
  }

  const isPowerOfTwo = (w) => Number.isInteger(w) && w >= 1 && (w & (w - 1)) === 0;

  function parity16(x) {
    let v = x ^ (x >>> 8);
    v ^= v >>> 4;
    v ^= v >>> 2;
    v ^= v >>> 1;
    return v & 1;
  }

  // Build `d` independent 2-universal hash rows into `Fin w`:
  // - mode === "guide": exact `exampleHash` from guide/CslibFrontierGuide/Streaming.lean (d=2, w=2)
  // - w = 2^m: exact GF(2) binary-matrix family `indexedHash` (isTwoUniversal_indexedHash) over
  //   injectively encoded `BitString n` (columns lazily extended per row/bit, order-independent)
  // - general w: Carter–Wegman 2-universal affine hash `((a * x + b) mod M_2203) mod w`
  //   (unformalized helper for non-power-of-two widths)
  function makeHashBank(d, w, seed, mode = "auto") {
    if (!Number.isInteger(d) || !Number.isInteger(w) || d < 1 || w < 1) {
      throw new Error("Depth d and width w must be positive integers");
    }
    if (mode === "guide" && d === 2 && w === 2) {
      return {
        family: "guide-exampleHash (low bit / high bit on Fin 4)",
        isFormalizedMatrix: false,
        hash(r, x) {
          const n = Number(x) & 3;
          return r === 0 ? n % 2 : Math.floor(n / 2);
        },
      };
    }
    const master = mulberry32U32(seed);
    if (isPowerOfTwo(w)) {
      const m = Math.round(Math.log2(w));
      // Each (row, output-bit) owns an independent uniform bit stream, so extending width `n`
      // for longer tokens never depends on query order and matches `indexedHash {n m}` exactly.
      const bitRows = Array.from({ length: d }, () =>
        Array.from({ length: m }, () => {
          const gen = mulberry32U32(master());
          return { gen, cols: [] };
        }));
      return {
        family: m === 0 ? "trivial Fin 1" : `indexedHash (GF(2) ${m}×n binary matrix, w = 2^${m})`,
        isFormalizedMatrix: true,
        hash(r, x) {
          const words = encodeTokenWords(x);
          let out = 0;
          const row = bitRows[r];
          for (let bit = 0; bit < m; bit++) {
            const br = row[bit];
            while (br.cols.length < words.length) br.cols.push(br.gen() & 0xffff);
            let p = 0;
            for (let i = 0; i < words.length; i++) p ^= parity16(br.cols[i] & words[i]);
            out |= p << bit;
          }
          return out;
        },
      };
    }
    const wBig = BigInt(w);
    const params = Array.from({ length: d }, () => ({
      a: sampleUniformModMersenne(master, 1n),
      b: sampleUniformModMersenne(master, 0n),
    }));
    return {
      family: `Carter–Wegman ((a·x + b) mod (2^2203−1)) mod ${w} (non-2^m helper)`,
      isFormalizedMatrix: false,
      hash(r, x) {
        const { a, b } = params[r];
        const code = encodeTokenBigInt(x);
        return Number(((a * code + b) % CW_PRIME) % wBig);
      },
    };
  }

  // ---- Exact Count-Min Operations (Cslib.DataStructure.CountMin.Basic) -----------------------
  // Stream s : Array<[item: string, weight: number]> (natural-number weights).
  function mass(stream) {
    let sum = 0;
    for (const [, c] of stream) sum += c;
    return sum;
  }

  function frequency(stream, x) {
    const key = String(x);
    let sum = 0;
    for (const [u, c] of stream) if (String(u) === key) sum += c;
    return sum;
  }

  function bucket(hashRow, stream, b) {
    let sum = 0;
    for (const [u, c] of stream) if (hashRow(u) === b) sum += c;
    return sum;
  }

  function noise(hashRow, stream, x) {
    const key = String(x);
    const hx = hashRow(key);
    let sum = 0;
    for (const [u, c] of stream) if (String(u) !== key && hashRow(u) === hx) sum += c;
    return sum;
  }

  function zero(d, w) {
    return Array.from({ length: d }, () => new Array(w).fill(0));
  }

  function update(hashFn, table, [x, c]) {
    if (!Number.isSafeInteger(c) || c < 0) {
      throw new RangeError(`Update weight must be a non-negative safe integer, got ${c}`);
    }
    return table.map((row, r) => {
      const next = row.slice();
      const col = hashFn(r, String(x));
      const sum = next[col] + c;
      if (!Number.isSafeInteger(sum)) {
        throw new RangeError("Stream total mass exceeds safe integer precision");
      }
      next[col] = sum;
      return next;
    });
  }

  function run(d, w, hashFn, stream) {
    let tbl = zero(d, w);
    for (const ev of stream) tbl = update(hashFn, tbl, ev);
    return tbl;
  }

  function merge(a, b) {
    return a.map((row, r) => row.map((v, c) => v + b[r][c]));
  }

  function tableEq(a, b) {
    return a.length === b.length && a.every((row, r) =>
      row.length === b[r].length && row.every((v, c) => v === b[r][c]));
  }

  function estimate(hashFn, table, x) {
    if (table.length === 0) throw new Error("estimate requires [NeZero d] (at least one row)");
    const key = String(x);
    let best = Infinity;
    for (let r = 0; r < table.length; r++) {
      const v = table[r][hashFn(r, key)];
      if (v < best) best = v;
    }
    return best;
  }

  function rowBreakdown(hashFn, table, stream, x) {
    const key = String(x);
    const f = frequency(stream, key);
    return table.map((row, r) => {
      const col = hashFn(r, key);
      const val = row[col];
      const n = noise((u) => hashFn(r, u), stream, key);
      return { row: r, bucket: col, counter: val, freq: f, noise: n };
    });
  }

  // Proved bounds from CslibFrontier/DataStructure/CountMin/Probability.lean:
  // - dens_estimate_error_le: Pr[est > f + ε·M] ≤ (w·ε)^(-d) for all ε > 0.
  // - At ε = e / w: Pr[est > f + (e/w)·M] ≤ e^(-d).
  // - At ε = 2 / w (dens_estimate_error_le_inv_two_pow): Pr[est > f + (2/w)·M] ≤ 2^(-d).
  function accuracyBounds(d, w, totalMass) {
    const epsEuler = Math.E / w;
    const deltaEuler = Math.min(1, Math.exp(-d));
    const epsTwo = 2 / w;
    const deltaTwo = Math.min(1, Math.pow(2, -d));
    return {
      epsEuler, deltaEuler, addEuler: epsEuler * totalMass,
      epsTwo, deltaTwo, addTwo: epsTwo * totalMass,
      expectedRowNoise: totalMass / w,
    };
  }

  // Empirical tail estimate across `trials` independent uniform seed banks for a fixed query `x`.
  function sampleErrorRate(d, w, stream, x, trials = 200, baseSeed = 1000) {
    const M = mass(stream);
    const f = frequency(stream, x);
    const bounds = accuracyBounds(d, w, M);
    let exceedEuler = 0, exceedTwo = 0, maxErr = 0, sumErr = 0;
    for (let t = 0; t < trials; t++) {
      const bank = makeHashBank(d, w, baseSeed + t * 7919, "auto");
      const tbl = run(d, w, bank.hash, stream);
      const est = estimate(bank.hash, tbl, x);
      const err = est - f;
      if (f + bounds.addEuler < est) exceedEuler++;
      if (f + bounds.addTwo < est) exceedTwo++;
      if (err > maxErr) maxErr = err;
      sumErr += err;
    }
    return {
      trials,
      rateEuler: exceedEuler / trials,
      boundEuler: bounds.deltaEuler,
      rateTwo: exceedTwo / trials,
      boundTwo: bounds.deltaTwo,
      meanError: sumErr / trials,
      maxError: maxErr,
    };
  }

  // ---- Stream Frequency Moments & Join Size (Cslib.Streaming.Frequency) ----------------------
  function exactJoinSize(s1, s2) {
    const c1 = new Map(), c2 = new Map();
    for (const [x, w] of s1) c1.set(String(x), (c1.get(String(x)) || 0) + w);
    for (const [x, w] of s2) c2.set(String(x), (c2.get(String(x)) || 0) + w);
    let sum = 0;
    for (const [k, v1] of c1.entries()) sum += v1 * (c2.get(k) || 0);
    return sum;
  }

  // Count-Min inner product `min_r ∑_b T₁[r,b] · T₂[r,b]` (Cormode–Muthukrishnan §4.2):
  // never underestimates `exactJoinSize(s1, s2)` because cross-terms in each bucket are ≥ 0.
  function sketchJoinEstimate(t1, t2) {
    let best = Infinity;
    for (let r = 0; r < t1.length; r++) {
      let dot = 0;
      for (let b = 0; b < t1[r].length; b++) dot += t1[r][b] * t2[r][b];
      if (dot < best) best = dot;
    }
    return best;
  }

  // Parse stream text: `"ann:3, bob:1, ann, cy:5"` -> `[["ann", 3], ["bob", 1], ["ann", 1], ["cy", 5]]`.
  function parseStream(text) {
    const raw = String(text).trim();
    if (!raw) return [];
    const items = raw.split(/[\s,;]+/).filter(Boolean);
    if (items.length > MAX_EVENTS) {
      throw new Error(`Keep streams under ${MAX_EVENTS} events for interactive inspection`);
    }
    return items.map((tok) => {
      const colon = tok.lastIndexOf(":");
      let key = tok;
      let weight = 1;
      if (colon > 0) {
        key = tok.slice(0, colon);
        const wStr = tok.slice(colon + 1);
        if (!/^\d+$/.test(wStr)) throw new Error(`Invalid natural-number weight in '${tok}'`);
        const norm = wStr.replace(/^0+/, "") || "0";
        if (norm.length > 10 || Number(norm) > MAX_EVENT_WEIGHT) {
          throw new Error(`Weight in '${key}:${wStr.slice(0, 12)}…' exceeds sandbox limit (${MAX_EVENT_WEIGHT.toLocaleString("en-US")})`);
        }
        weight = Number(norm);
      }
      if (key.length > MAX_TOKEN_LEN) {
        throw new Error(`Token '${key.slice(0, 20)}…' exceeds ${MAX_TOKEN_LEN}-character limit`);
      }
      return [key, weight];
    });
  }

  function distinctItems(stream, extra = []) {
    const seen = new Set();
    const out = [];
    for (const [x] of stream) {
      const k = String(x);
      if (!seen.has(k)) { seen.add(k); out.push(k); }
    }
    for (const x of extra) {
      const k = String(x);
      if (!seen.has(k)) { seen.add(k); out.push(k); }
    }
    return out;
  }

  // ---- Presets -------------------------------------------------------------------------------
  const PRESETS = [
    {
      id: "zipfian",
      label: "Zipfian heavy hitters (w=8, d=4)",
      d: 4, w: 8, seed: 42, mode: "auto",
      stream: "api:18, auth:9, sql:6, cache:4, log:3, dns:2, metrics:2, cron:1, mail:1, cdn:1, tls:1, ssh:1, ghost:0",
      secondStream: "api:5, sql:8, cache:3, jobs:4",
      query: "cache",
      blurb: "Power-of-two width w = 8 uses the formalized GF(2) 3×n binary-matrix family (indexedHash) over injectively framed token bit strings. Click any item below to see its d = 4 addressed buckets decomposed into true frequency + collision noise.",
    },
    {
      id: "guide-fin4",
      label: "Guide Fin 4 example (w=2, d=2)",
      d: 2, w: 2, seed: 1, mode: "guide",
      stream: "0:2, 1:3, 2:5",
      secondStream: "1:2, 2:1",
      query: "3",
      blurb: "Exact example from guide/CslibFrontierGuide/Streaming.lean: rows hash low and high bits of Fin 4, giving counter matrix [[7, 3], [5, 5]] and estimates [5, 3, 5, 3]. Absent item 3 has frequency 0 but estimate 3!",
    },
    {
      id: "collisions",
      label: "Narrow-table collision cancellation",
      d: 4, w: 4, seed: 7, mode: "auto",
      stream: "whale:25, shark:12, minnow:2, krill:1, coral:1, kelp:1, seal:3, gull:1",
      secondStream: "minnow:6, whale:1, crab:5",
      query: "minnow",
      blurb: "minnow collides with whale (weight 25) in some rows, driving those buckets to 27+, yet a single collision-free row rescues estimate(minnow) via the row minimum!",
    },
    {
      id: "merge-demo",
      label: "Distributed merge & non-additivity",
      d: 3, w: 4, seed: 19, mode: "auto",
      stream: "a:4, b:6, c:3, d:5, e:2, a:3, f:4, c:2",
      secondStream: "a:2, c:4, e:3",
      query: "e",
      blurb: "Slide the partition split below: merge (run h s₁) (run h s₂) equals run h (s₁ ++ s₂) cell-for-cell (run_append), even when point estimates satisfy est(s₁ ++ s₂) > est(s₁) + est(s₂) because min is superadditive!",
    },
    {
      id: "sql-join",
      label: "SQL emp ⋈ dept join streams",
      d: 4, w: 8, seed: 11, mode: "auto",
      stream: "dept1:3, dept2:2, dept3:1, dept4:1",
      secondStream: "dept1:2, dept2:1, dept5:3",
      query: "dept1",
      blurb: "Connects Count-Min to Cslib.Streaming.joinSize and the SQL lab: hashing both relations' non-null join keys with the same seed bank estimates |R ⋈ S| = ∑ count_R(k)·count_S(k) from one pass per table.",
    },
  ];

  // ---- Interactive DOM view ------------------------------------------------------------------
  function mount(container, ctx) {
    const { esc, apiLink, guideLink, copyText, leanWebUrl, snippets, setPresetHash } = ctx;
    let state = {
      presetId: PRESETS[0].id,
      d: PRESETS[0].d,
      w: PRESETS[0].w,
      seed: PRESETS[0].seed,
      mode: PRESETS[0].mode,
      streamText: PRESETS[0].stream,
      secondText: PRESETS[0].secondStream,
      query: PRESETS[0].query,
      blurb: PRESETS[0].blurb,
      splitIdx: 4,
      prefixLen: null, // null = full stream
    };
    let streamTimer = null;
    let secondTimer = null;
    let mcCache = null;

    function getCachedMC(d, w, seed, activeStream, qItem, allowCompute) {
      const key = JSON.stringify([d, w, seed, qItem, activeStream]);
      if (mcCache && mcCache.key === key) return mcCache.res;
      if (!allowCompute) return null;
      const res = sampleErrorRate(d, w, activeStream, qItem, 200, seed + 100);
      mcCache = { key, res };
      return res;
    }

    function loadPreset(id) {
      const p = PRESETS.find((x) => x.id === id) || PRESETS[0];
      state.presetId = p.id;
      state.d = p.d;
      state.w = p.w;
      state.seed = p.seed;
      state.mode = p.mode;
      state.streamText = p.stream;
      state.secondText = p.secondStream;
      state.query = p.query;
      state.blurb = p.blurb;
      state.prefixLen = null;
      state.splitIdx = Math.max(1, Math.floor(parseStream(p.stream).length / 2));
    }

    function renderErrorChart(items, bank, tbl, activeStream, bounds) {
      const shown = items.slice(0, 12);
      if (shown.length === 0) return "";
      const rows = shown.map((x) => {
        const f = frequency(activeStream, x);
        const est = estimate(bank.hash, tbl, x);
        const cap = f + bounds.addEuler;
        return { x, f, est, cap };
      });
      const maxV = Math.max(1, ...rows.map((r) => Math.max(r.est, r.cap)));
      const ticks = Array.from({ length: 5 }, (_, k) => {
        const v = (maxV * k) / 4;
        return { v, lbl: v.toFixed(v >= 10 ? 0 : 1) };
      });
      const maxTickLen = Math.max(...ticks.map((t) => t.lbl.length));
      const W = 560, H = 220, m = { l: Math.max(44, Math.ceil(maxTickLen * 6.8) + 12), r: 14, t: 14, b: 36 };
      const iw = W - m.l - m.r, ih = H - m.t - m.b;
      const y = (v) => m.t + ih - (v / maxV) * ih;
      const slot = iw / rows.length;
      const bw = Math.min(28, slot * 0.56);

      let svg = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="True frequency versus Count-Min estimate and Markov bound">`;
      for (const tk of ticks) {
        svg += `<line x1="${m.l}" x2="${W - m.r}" y1="${y(tk.v).toFixed(1)}" y2="${y(tk.v).toFixed(1)}" stroke="var(--line)"/>` +
          `<text x="${m.l - 6}" y="${(y(tk.v) + 4).toFixed(1)}" text-anchor="end" font-size="10.5" fill="var(--ink2)">${tk.lbl}</text>`;
      }
      rows.forEach((r, i) => {
        const cx = m.l + slot * (i + 0.5);
        const isSel = r.x === state.query;
        const overH = y(r.f) - y(r.est);
        const trueH = m.t + ih - y(r.f);
        // True frequency bar
        svg += `<rect x="${(cx - bw / 2).toFixed(1)}" y="${y(r.f).toFixed(1)}" width="${bw.toFixed(1)}" height="${Math.max(0, trueH).toFixed(1)}" fill="var(--s1)" opacity="${isSel ? 1 : 0.78}"/>`;
        // Non-negative collision overestimate stacked above true frequency
        if (r.est > r.f) {
          svg += `<rect x="${(cx - bw / 2).toFixed(1)}" y="${y(r.est).toFixed(1)}" width="${bw.toFixed(1)}" height="${Math.max(0, overH).toFixed(1)}" fill="var(--s2)" opacity="${isSel ? 1 : 0.8}"/>`;
        }
        // Threshold tick f + (e/w) M
        svg += `<line x1="${(cx - bw * 0.65).toFixed(1)}" x2="${(cx + bw * 0.65).toFixed(1)}" y1="${y(r.cap).toFixed(1)}" y2="${y(r.cap).toFixed(1)}" stroke="var(--s3)" stroke-width="2"/>`;
        const lbl = r.x.length > 7 ? r.x.slice(0, 6) + "…" : r.x;
        svg += `<text x="${cx.toFixed(1)}" y="${H - 12}" text-anchor="middle" font-size="10.5" font-weight="${isSel ? 700 : 400}" fill="${isSel ? "var(--ink)" : "var(--ink2)"}">${esc(lbl)}</text>`;
      });
      svg += `</svg>`;
      return svg;
    }

    function buildMergeHtml(bank, tbl, activeStream, qItem, qEst, cut) {
      const s1 = activeStream.slice(0, cut), s2 = activeStream.slice(cut);
      const t1 = run(state.d, state.w, bank.hash, s1);
      const t2 = run(state.d, state.w, bank.hash, s2);
      const mergeExact = tableEq(merge(t1, t2), tbl);
      const est1 = estimate(bank.hash, t1, qItem), est2 = estimate(bank.hash, t2, qItem);
      return `<code>merge (run h s₁) (run h s₂) == run h (s₁ ++ s₂)</code>:
        <span class="badge badge-good">${mergeExact ? `✓ all ${state.d * state.w} cells identical` : "✗"}</span><br>
        Point query on <code>${esc(qItem)}</code>: <code>est(s₁) + est(s₂) = ${est1} + ${est2} = ${est1 + est2}</code> vs.
        <code>est(s₁ ++ s₂) = ${qEst}</code>
        ${qEst !== est1 + est2 ? `<span class="badge badge-warn">min is not additive!</span>` : `<span class="muted">(equal here)</span>`}`;
    }

    function buildDynamicParts(fullStream, secondStream, computeMC) {
      const effMode = state.mode === "guide" && state.d === 2 && state.w === 2 ? "guide" : "auto";
      const pLen = state.prefixLen === null ? fullStream.length : Math.min(fullStream.length, state.prefixLen);
      const activeStream = fullStream.slice(0, pLen);
      const bank = makeHashBank(state.d, state.w, state.seed, effMode);
      const tbl = run(state.d, state.w, bank.hash, activeStream);
      const M = mass(activeStream);
      const bounds = accuracyBounds(state.d, state.w, M);

      const extras = effMode === "guide" ? ["0", "1", "2", "3"] : [state.query];
      const items = distinctItems(activeStream, extras.filter(Boolean));
      const qItem = state.query || items[0] || "x";
      const qFreq = frequency(activeStream, qItem);
      const qEst = estimate(bank.hash, tbl, qItem);
      const breakdown = rowBreakdown(bank.hash, tbl, activeStream, qItem);
      const minRowIdx = breakdown.findIndex((b) => b.counter === qEst);

      const allNoUnder = items.every((x) => frequency(activeStream, x) <= estimate(bank.hash, tbl, x));
      const allLeMass = tbl.every((row) => row.every((c) => c <= M));

      const cut = Math.max(0, Math.min(activeStream.length, state.splitIdx));
      const mergeHtml = buildMergeHtml(bank, tbl, activeStream, qItem, qEst, cut);
      const mc = getCachedMC(state.d, state.w, state.seed, activeStream, qItem, computeMC);

      const tSecond = run(state.d, state.w, bank.hash, secondStream);
      const trueJoin = exactJoinSize(activeStream, secondStream);
      const estJoin = sketchJoinEstimate(tbl, tSecond);

      const colHeads = Array.from({ length: state.w }, (_, b) => `<th class="r mono num">b${b}</th>`).join("");
      const matrixRows = tbl.map((row, r) => {
        const hitCol = breakdown[r].bucket;
        const isMin = r === minRowIdx;
        const cells = row.map((val, b) => {
          const isHit = b === hitCol;
          const cls = isHit ? (isMin ? "cm-cell cm-min" : "cm-cell cm-hit") : "cm-cell";
          const intensity = M > 0 && !isHit ? `background:rgba(42,120,214,${(0.18 * val / M).toFixed(3)})` : "";
          return `<td class="r mono num ${cls}" style="${intensity}" title="row ${r}, bucket ${b}: counter = ${val}">${val}${isHit ? (isMin ? " ★" : " •") : ""}</td>`;
        }).join("");
        return `<tr><th scope="row" class="mono small">h<sub>${r}</sub> → b${hitCol}</th>${cells}` +
          `<td class="small mono r">${qFreq} + <span class="muted">${breakdown[r].noise} noise</span></td></tr>`;
      }).join("");

      const itemChips = items.map((x) => {
        const f = frequency(activeStream, x), e = estimate(bank.hash, tbl, x);
        return `<button class="chip mono" type="button" data-qitem="${esc(x)}" aria-pressed="${x === qItem}">` +
          `${esc(x)} <span class="muted">(${f}→${e})</span></button>`;
      }).join("");

      const tilesHtml = `
        <div class="card tile"><span class="label">Query <code>${esc(qItem)}</code>: true ≤ est</span>
          <span class="value num">${qFreq} ≤ ${qEst}</span>
          <span class="note">overestimate +${qEst - qFreq} (min at row h<sub>${minRowIdx}</sub>)</span></div>
        <div class="card tile"><span class="label">ε = e/w additive window</span>
          <span class="value num">+${bounds.addEuler.toFixed(1)}</span>
          <span class="note">ε = ${bounds.epsEuler.toFixed(3)}, δ ≤ e<sup>−${state.d}</sup> = ${(100 * bounds.deltaEuler).toFixed(2)}% (M = ${M})</span></div>
        <div class="card tile"><span class="label">Base-2 bound (ε = 2/w)</span>
          <span class="value num">+${bounds.addTwo.toFixed(1)}</span>
          <span class="note">δ ≤ 2<sup>−${state.d}</sup> = 1/${Math.pow(2, state.d)} (${(100 * bounds.deltaTwo).toFixed(2)}%)</span></div>
        <div class="card tile"><span class="label">Space: d × w counters</span>
          <span class="value num">${state.d * state.w}</span>
          <span class="note">${activeStream.length} events (${items.length} distinct items)</span></div>`;

      const tableTitleHtml = `Counter Table <code>Table ${state.d} ${state.w}</code> <span class="muted small">(${esc(bank.family)})</span>`;
      const tableWrapHtml = `
        <div class="controls" style="margin-bottom:8px">
          <span class="small muted">Inspect item (true→est):</span>
          <div class="chips">${itemChips}</div>
        </div>
        <div class="table-scroll"><table class="compact">
          <thead><tr><th>Row hash</th>${colHeads}<th class="r"><code>freq + noise</code></th></tr></thead>
          <tbody>${matrixRows}</tbody>
        </table></div>
        <p class="small muted" style="margin:8px 0 0">
          <b>★</b> marks minimum counter <code>estimate h t "${esc(qItem)}" = ${qEst}</code>;
          <b>•</b> marks other rows' addressed buckets.
          Deterministic checks: <code>∀ x, frequency ≤ estimate</code>: <span class="badge badge-good">${allNoUnder ? "✓ holds" : "✗"}</span> ·
          <code>∀ r b, get t r b ≤ mass (${M})</code>: <span class="badge badge-good">${allLeMass ? "✓ holds" : "✗"}</span>.
          ${!bank.isFormalizedMatrix && effMode !== "guide" ? ` Non-<code>2^m</code> width <code>w = ${state.w}</code> uses an unformalized Carter–Wegman 2-universal prime hash; select <code>w ∈ {2, 4, 8, 16}</code> for the formalized GF(2) <code>indexedHash</code>.` : ""}
        </p>`;

      const chartHtml = renderErrorChart(items, bank, tbl, activeStream, bounds);
      const mcHtml = mc
        ? `Across <b>${mc.trials}</b> fresh uniform seed banks on fixed query <code>${esc(qItem)}</code>:
            exceeded <code>f + (e/w)·M</code> on <b>${(100 * mc.rateEuler).toFixed(1)}%</b> (proved ≤ <b>${(100 * mc.boundEuler).toFixed(1)}%</b>);
            exceeded <code>f + (2/w)·M</code> on <b>${(100 * mc.rateTwo).toFixed(1)}%</b> (proved ≤ <b>${(100 * mc.boundTwo).toFixed(1)}%</b>,
            ${apiLink("CslibFrontier/DataStructure/CountMin/Probability", "Cslib.DataStructure.CountMin.dens_estimate_error_le_inv_two_pow", "dens_estimate_error_le_inv_two_pow")}).
            <span class="muted">Scope: stream and query fixed prior to seed sampling, insertion-only.</span>`
        : `<span class="muted">Release slider to recompute 200-trial empirical bound for d = ${state.d}, w = ${state.w}, step ${pLen}/${fullStream.length}…</span>`;

      const joinHtml = `Exact <code>joinSize R S = ∑ f_R(x)·f_S(x)</code> = <b>${trueJoin}</b> ·
        Count-Min inner product <code>min_r ⟨T_R[r], T_S[r]⟩</code> = <b>${estJoin}</b>
        <span class="badge badge-good">✓ ${trueJoin} ≤ ${estJoin}</span>
        <span class="muted">(for unbiased 4-wise tug-of-war join signatures with variance ≤ 2 F₂(R) F₂(S), see <code>Streaming.joinSketch</code>).</span>`;

      return {
        bank, tbl, activeStream, pLen, qItem, qEst, cut,
        tilesHtml, tableTitleHtml, tableWrapHtml, chartHtml, mcHtml, mergeHtml, joinHtml,
      };
    }

    function render() {
      if (streamTimer !== null) { clearTimeout(streamTimer); streamTimer = null; }
      if (secondTimer !== null) { clearTimeout(secondTimer); secondTimer = null; }
      let fullStream = null, secondStream = [], parseErr = null;
      try {
        fullStream = parseStream(state.streamText);
        secondStream = parseStream(state.secondText);
      } catch (e) {
        parseErr = e.message;
      }

      const presetBtns = PRESETS.map((p) =>
        `<button class="chip" type="button" data-preset="${esc(p.id)}" aria-pressed="${p.id === state.presetId}">${esc(p.label)}</button>`
      ).join("");

      let bodyHtml = "";
      let live = null;
      if (parseErr) {
        bodyHtml = `<div class="callout callout-bad" style="margin-top:12px"><b>Stream error:</b> ${esc(parseErr)}</div>`;
      } else {
        live = buildDynamicParts(fullStream, secondStream, true);
        bodyHtml = `
          <div id="cm-tiles" class="tiles" style="margin:12px 0">${live.tilesHtml}</div>

          <div class="card">
            <div class="card-head">
              <h3 id="cm-table-title">${live.tableTitleHtml}</h3>
              <span class="small">${apiLink("CslibFrontier/DataStructure/CountMin/Basic", "Cslib.DataStructure.CountMin.frequency_le_estimate_run", "frequency_le_estimate_run")} · ${apiLink("CslibFrontier/DataStructure/CountMin/LinearHash", "Cslib.DataStructure.CountMin.isTwoUniversal_indexedHash", "isTwoUniversal_indexedHash")}</span>
            </div>
            <div class="controls" style="margin-top:8px">
              <label class="small">Depth d = <b id="cm-d-val">${state.d}</b>
                <input id="cm-d" type="range" min="1" max="8" value="${state.d}"></label>
              <label class="small">Width w = <b>${state.w}</b>
                <select id="cm-w">${[2, 4, 5, 8, 12, 16].map((v) => `<option value="${v}"${v === state.w ? " selected" : ""}>${v}${isPowerOfTwo(v) ? ` (2^${Math.round(Math.log2(v))} GF(2))` : ""}</option>`).join("")}</select></label>
              <button class="chip" type="button" id="cm-reroll">↻ Resample seeds (#${state.seed})</button>
              <label class="small">Stream step (<span id="cm-prefix-val">${live.pLen}/${fullStream.length}</span>):
                <input id="cm-prefix" type="range" min="0" max="${fullStream.length}" value="${live.pLen}"></label>
            </div>
            <div id="cm-table-wrap">${live.tableWrapHtml}</div>
          </div>

          <div class="grid-2" style="margin-top:14px">
            <div class="card">
              <div class="card-head">
                <h3>Error vs. Proved Markov Bound</h3>
                <span class="small">${apiLink("CslibFrontier/DataStructure/CountMin/Probability", "Cslib.DataStructure.CountMin.dens_estimate_error_le", "dens_estimate_error_le")}</span>
              </div>
              <div id="cm-chart-wrap">${live.chartHtml}</div>
              <div class="legend small">
                <span><span class="key" style="background:var(--s1)"></span>True <code>frequency</code></span>
                <span><span class="key" style="background:var(--s2)"></span>Collision overestimate</span>
                <span><span class="key" style="background:var(--s3)"></span>Threshold <code>f + (e/w)·M</code></span>
              </div>
              <p id="cm-mc-wrap" class="small" style="margin:8px 0 0">${live.mcHtml}</p>
            </div>

            <div class="stack">
              <div class="card">
                <div class="card-head">
                  <h3>Merge Homomorphism (<code>run_append</code>)</h3>
                  <span class="small">${apiLink("CslibFrontier/DataStructure/CountMin/Basic", "Cslib.DataStructure.CountMin.run_append", "run_append")}</span>
                </div>
                <div class="controls" style="margin:6px 0">
                  <label class="small">Split <code>s = s₁ ++ s₂</code> at event <b id="cm-split-val">${live.cut}</b> / <span id="cm-split-max">${live.activeStream.length}</span>:
                    <input id="cm-split" type="range" min="0" max="${live.activeStream.length}" value="${live.cut}"></label>
                </div>
                <p id="cm-merge-wrap" class="small" style="margin:0">${live.mergeHtml}</p>
              </div>

              <div class="card">
                <div class="card-head">
                  <h3>Stream Join-Size Estimator (<code>|R ⋈ S|</code>)</h3>
                  <span class="small">${apiLink("CslibFrontier/Computability/Streaming/Frequency", "Cslib.Streaming.joinSize", "joinSize")} · ${apiLink("CslibFrontier/Computability/Streaming/JoinSize", "Cslib.Streaming.joinSketch", "joinSketch")}</span>
                </div>
                <label class="small" for="cm-s2">Right stream <code>S</code> (hashed with same seed bank):</label>
                <input id="cm-s2" class="code-input mono" type="text" value="${esc(state.secondText)}" spellcheck="false" style="margin:4px 0 8px">
                <p id="cm-join-wrap" class="small" style="margin:0">${live.joinHtml}</p>
              </div>
            </div>
          </div>
        `;
      }

      container.innerHTML = `
        <div class="lab-intro">
          <div>
            <h2>Count-Min Sketch &amp; Join-Size Estimator</h2>
            <p class="sub">Weighted insertion streams over <code>d × w</code> counter tables: two-universal binary-matrix
              hashing, deterministic non-underestimation, table merging, and Markov error bounds.</p>
          </div>
          <div class="links">
            ${guideLink("Streaming-and-Sketching/", "Guide: Streaming & Sketching")}
            ${apiLink("CslibFrontier/DataStructure/CountMin/Basic", "Cslib.DataStructure.CountMin.run", "CountMin.Basic")}
            ${apiLink("CslibFrontier/DataStructure/CountMin/Probability", "Cslib.DataStructure.CountMin.dens_estimate_error_le", "CountMin.Probability")}
            ${apiLink("CslibFrontier/DataStructure/CountMin/Program", "Cslib.DataStructure.CountMin.sampleQuery_error_le_inv_two_pow", "CountMin.Program")}
          </div>
        </div>

        <div class="controls"><span class="small muted">Presets:</span><div class="chips">${presetBtns}</div></div>
        <p class="callout small">${esc(state.blurb)}</p>

        <div class="card">
          <div class="card-head">
            <label for="cm-stream"><strong>Weighted Insertion Stream</strong> <span class="muted small">(<code>item:weight</code> pairs, e.g. <code>api:10, sql:4, cache</code>)</span></label>
            <div class="btn-row">
              <button class="chip" type="button" id="cm-copy-lean">Copy Lean snippet</button>
              <a class="chip" href="${esc(leanWebUrl(snippets.streaming))}" target="_blank" rel="noopener">Open excerpt in Lean 4 Web ↗</a>
            </div>
          </div>
          <input id="cm-stream" class="code-input mono" type="text" value="${esc(state.streamText)}" spellcheck="false">
        </div>

        ${bodyHtml}
      `;

      const bindQItems = (scope) => {
        if (!scope || !scope.querySelectorAll) return;
        scope.querySelectorAll("[data-qitem]").forEach((b) => {
          b.onclick = () => { state.query = b.dataset.qitem; render(); };
        });
      };

      const patchDynamic = (computeMC) => {
        if (!fullStream) return;
        live = buildDynamicParts(fullStream, secondStream, computeMC);
        const setHtml = (sel, h) => { const el = container.querySelector(sel); if (el) el.innerHTML = h; };
        const setText = (sel, t) => { const el = container.querySelector(sel); if (el) el.textContent = t; };
        setText("#cm-d-val", String(state.d));
        setText("#cm-prefix-val", `${live.pLen}/${fullStream.length}`);
        setHtml("#cm-tiles", live.tilesHtml);
        setHtml("#cm-table-title", live.tableTitleHtml);
        const tw = container.querySelector("#cm-table-wrap");
        if (tw) { tw.innerHTML = live.tableWrapHtml; bindQItems(tw); }
        setHtml("#cm-chart-wrap", live.chartHtml);
        setHtml("#cm-mc-wrap", live.mcHtml);
        setText("#cm-split-val", String(live.cut));
        setText("#cm-split-max", String(live.activeStream.length));
        const sp = container.querySelector("#cm-split");
        if (sp) { sp.max = String(live.activeStream.length); sp.value = String(live.cut); }
        setHtml("#cm-merge-wrap", live.mergeHtml);
        setHtml("#cm-join-wrap", live.joinHtml);
      };

      container.querySelectorAll("[data-preset]").forEach((b) => {
        b.onclick = () => {
          loadPreset(b.dataset.preset);
          setPresetHash("streaming", state.presetId);
          render();
        };
      });
      const guidePreset = PRESETS.find((p) => p.id === "guide-fin4");
      const sInp = container.querySelector("#cm-stream");
      sInp.oninput = () => {
        state.streamText = sInp.value;
        state.prefixLen = null;
        if (state.mode === "guide" && (!guidePreset || sInp.value.trim() !== guidePreset.stream)) {
          state.mode = "auto";
        }
        if (streamTimer !== null) clearTimeout(streamTimer);
        streamTimer = setTimeout(() => {
          streamTimer = null;
          const p = sInp.selectionStart;
          render();
          const nx = container.querySelector("#cm-stream");
          if (nx && !container.hidden) { nx.focus(); nx.setSelectionRange(p, p); }
        }, 250);
      };
      const s2Inp = container.querySelector("#cm-s2");
      if (s2Inp) {
        s2Inp.oninput = () => {
          state.secondText = s2Inp.value;
          if (secondTimer !== null) clearTimeout(secondTimer);
          secondTimer = setTimeout(() => {
            secondTimer = null;
            const p = s2Inp.selectionStart;
            render();
            const nx = container.querySelector("#cm-s2");
            if (nx && !container.hidden) { nx.focus(); nx.setSelectionRange(p, p); }
          }, 250);
        };
      }
      const dEl = container.querySelector("#cm-d");
      if (dEl) {
        dEl.oninput = () => { state.d = Number(dEl.value); state.mode = "auto"; patchDynamic(false); };
        dEl.onchange = () => { state.d = Number(dEl.value); state.mode = "auto"; patchDynamic(true); };
      }
      const wEl = container.querySelector("#cm-w");
      if (wEl) wEl.onchange = () => { state.w = Number(wEl.value); state.mode = "auto"; render(); };
      const reroll = container.querySelector("#cm-reroll");
      if (reroll) reroll.onclick = () => { state.seed = (state.seed + 13) % 10000; state.mode = "auto"; render(); };
      const pref = container.querySelector("#cm-prefix");
      if (pref) {
        pref.oninput = () => { state.prefixLen = Number(pref.value); patchDynamic(false); };
        pref.onchange = () => { state.prefixLen = Number(pref.value); patchDynamic(true); };
      }
      const spl = container.querySelector("#cm-split");
      if (spl) {
        spl.oninput = () => {
          if (!live) return;
          const cut = Math.max(0, Math.min(live.activeStream.length, Number(spl.value)));
          state.splitIdx = cut;
          const sv = container.querySelector("#cm-split-val");
          if (sv) sv.textContent = String(cut);
          const mw = container.querySelector("#cm-merge-wrap");
          if (mw) mw.innerHTML = buildMergeHtml(live.bank, live.tbl, live.activeStream, live.qItem, live.qEst, cut);
        };
      }
      bindQItems(container);
      container.querySelector("#cm-copy-lean").onclick = (ev) => {
        copyText(ev.currentTarget, snippets.streaming, "Copied Lean snippet!");
      };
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

  const exported = {
    isPowerOfTwo, encodeTokenWords, encodeTokenBigInt, makeHashBank,
    mass, frequency, bucket, noise,
    zero, update, run, merge, tableEq, estimate, rowBreakdown,
    accuracyBounds, sampleErrorRate, exactJoinSize, sketchJoinEstimate,
    parseStream, distinctItems, PRESETS, mount,
  };

  if (typeof module !== "undefined" && module.exports) module.exports = exported;
  root.PlaygroundStreaming = exported;
})(typeof globalThis !== "undefined" ? globalThis : this);
