// Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Samuel Schlesinger
//
// Zero-dependency differential test suite for all five playground JS mirrors.
"use strict";

const assert = require("node:assert/strict");
const SQL = require("./site/sql.js");
const Red = require("./site/reductions.js");
const SAT = require("./site/sat.js");
const CM = require("./site/streaming.js");
const GS = require("./site/matching.js");
const Snip = require("./site/lean_snippets.js");

let passed = 0;
function test(name, fn) {
  fn();
  passed++;
}

// ============================================================================================
// 1. SQL Engine — Kleene 3VL, Scalar Ops, Bag Semantics, JoinSize, Verified & Unsound Rewrites
// ============================================================================================

test("SQL: Kleene 3-valued truth tables, De Morgan, Kleene law, and failure of LEM", () => {
  const V = SQL.TRUTH_VALUES;
  // Linear order: and = min, or = max; involution + De Morgan + Kleene law
  for (const a of V) {
    assert.equal(SQL.truthNot(SQL.truthNot(a)), a);
    assert.equal(SQL.truthOr(a, "false"), a);
    assert.equal(SQL.truthAnd(a, "true"), a);
    assert.equal(SQL.truthOr(a, "true"), "true");
    assert.equal(SQL.truthAnd(a, "false"), "false");
    for (const b of V) {
      assert.equal(SQL.truthAnd(a, b), SQL.truthAnd(b, a));
      assert.equal(SQL.truthOr(a, b), SQL.truthOr(b, a));
      assert.equal(SQL.truthNot(SQL.truthAnd(a, b)), SQL.truthOr(SQL.truthNot(a), SQL.truthNot(b)));
      assert.equal(SQL.truthNot(SQL.truthOr(a, b)), SQL.truthAnd(SQL.truthNot(a), SQL.truthNot(b)));
      // Kleene's law: a ⊓ ¬a ≤ b ⊔ ¬b
      assert.ok(SQL.truthRank(SQL.truthAnd(a, SQL.truthNot(a))) <=
        SQL.truthRank(SQL.truthOr(b, SQL.truthNot(b))));
    }
  }
  // Excluded middle & non-contradiction fail on unknown (Truth.unknown_sup_not_unknown)
  assert.equal(SQL.truthOr("unknown", SQL.truthNot("unknown")), "unknown");
  assert.equal(SQL.truthAnd("unknown", SQL.truthNot("unknown")), "unknown");
  assert.equal(SQL.truthIsTrue("true"), true);
  assert.equal(SQL.truthIsTrue("unknown"), false);
  assert.equal(SQL.truthIsTrue("false"), false);
});

test("SQL: strict scalar operators, NULL propagation, division truncation, and inList", () => {
  // NULL / 0 = NULL, 1 / 0 = divisionByZero, NULL + 'a' = typeMismatch (Scalar.lean)
  assert.deepEqual(SQL.evalBinOp({ kind: "arith", op: "div" }, null, SQL.vInt(0n)), { ok: true, val: null });
  assert.deepEqual(SQL.evalBinOp({ kind: "arith", op: "div" }, SQL.vInt(1n), SQL.vInt(0n)),
    { ok: false, err: "divisionByZero" });
  assert.deepEqual(SQL.evalBinOp({ kind: "arith", op: "add" }, null, SQL.vText("a")),
    { ok: false, err: "typeMismatch" });
  // Truncation toward zero & dividend-sign remainder (Int.tdiv / Int.tmod)
  assert.deepEqual(SQL.evalArith("div", -7n, 3n), { ok: true, val: -2n });
  assert.deepEqual(SQL.evalArith("mod", -7n, 3n), { ok: true, val: -1n });
  // Comparisons: NULL = NULL -> unknown (none datum); negate & swap laws
  const sampleDatums = [null, SQL.vInt(-1n), SQL.vInt(0n), SQL.vInt(1n), SQL.vText("a"), SQL.vBool(false)];
  for (const op of Object.keys(SQL.CMP_NEGATE)) {
    for (const a of sampleDatums) {
      for (const b of sampleDatums) {
        const neg = SQL.evalBinOp({ kind: "cmp", op: SQL.CMP_NEGATE[op] }, a, b);
        const raw = SQL.evalBinOp({ kind: "cmp", op }, a, b);
        const thenNot = raw.ok ? SQL.evalUnOp("not", raw.val) : raw;
        assert.deepEqual(neg, thenNot);
        assert.deepEqual(
          SQL.evalBinOp({ kind: "cmp", op: SQL.CMP_SWAP[op] }, b, a),
          raw
        );
      }
    }
  }
  // Three-valued inList (Datum.inList_eq_ok)
  assert.deepEqual(SQL.datumInList(null, []), { ok: true, val: "false" }); // NULL IN () = FALSE!
  assert.deepEqual(SQL.datumInList(SQL.vInt(1n), [SQL.vInt(1n), null]), { ok: true, val: "true" });
  assert.deepEqual(SQL.datumInList(SQL.vInt(1n), [SQL.vInt(2n), null]), { ok: true, val: "unknown" });
  assert.deepEqual(SQL.datumInList(SQL.vInt(1n), [SQL.vInt(2n), SQL.vInt(3n)]), { ok: true, val: "false" });
  // Strict even after early TRUE match: 1 IN (1, 'a') = typeMismatch
  assert.deepEqual(SQL.datumInList(SQL.vInt(1n), [SQL.vInt(1n), SQL.vText("a")]),
    { ok: false, err: "typeMismatch" });
});

test("SQL: exact guide/CslibFrontierGuide/SQL.lean examples & JoinSize theorem", () => {
  const S = SQL.DEFAULT_SCHEMA;
  const D = SQL.defaultDb();
  assert.equal(SQL.dbConforms(S, D), true);

  // WHERE dept <> 1 -> [] (cy dropped because unknown!)
  const r1 = SQL.evalQuery(S, D, SQL.parseSQL(S, "SELECT * FROM emp WHERE dept <> 1"));
  assert.equal(r1.ok, true);
  assert.equal(r1.val.length, 0);

  // WHERE dept IS NULL -> [('cy', NULL)]
  const r2 = SQL.evalQuery(S, D, SQL.parseSQL(S, "SELECT * FROM emp WHERE dept IS NULL"));
  assert.equal(r2.ok, true);
  assert.equal(r2.val.length, 1);
  assert.equal(r2.val[0][0].val, "cy");
  assert.equal(r2.val[0][1], null);

  // SELECT dept / 0 FROM emp -> divisionByZero
  const r3 = SQL.evalQuery(S, D, SQL.parseSQL(S, "SELECT dept / 0 FROM emp"));
  assert.deepEqual(r3, { ok: false, err: "divisionByZero" });

  // CASE is non-strict in untaken branch!
  const rCase = SQL.evalQuery(S, D, SQL.parseSQL(S, "SELECT CASE WHEN TRUE THEN 42 ELSE 1 / 0 END FROM emp"));
  assert.equal(rCase.ok, true);
  assert.equal(rCase.val.length, 4);

  // emp JOIN dept ON emp.dept = dept.id -> 6 rows, matching joinSize = 6 (not 7!)
  const qJoin = SQL.parseSQL(S, "SELECT * FROM emp JOIN dept ON emp.dept = dept.id");
  const tr = SQL.evalQueryWithTrace(S, D, qJoin);
  assert.equal(tr.result.ok, true);
  assert.equal(tr.result.val.length, 6);
  assert.equal(tr.joinInfo.joinSizeNonNull, 6);
  assert.equal(tr.joinInfo.joinSizeWithNull, 7);
  assert.equal(tr.joinInfo.nullWouldInflate, true);

  // Self-join = F2 = 3^2 = 9
  const qSelf = SQL.parseSQL(S, "SELECT e1.name, e2.name FROM emp e1 JOIN emp e2 ON e1.dept = e2.dept");
  const rSelf = SQL.evalQuery(S, D, qSelf);
  assert.equal(rSelf.ok, true);
  assert.equal(rSelf.val.length, 9);

  // DISTINCT keeps last copy and equates NULL with NULL
  const qDist = SQL.parseSQL(S, "SELECT DISTINCT * FROM emp");
  const rDist = SQL.evalQuery(S, D, qDist);
  assert.equal(rDist.ok, true);
  assert.equal(rDist.val.length, 3);
  assert.equal(rDist.val[2][0].val, "ann"); // Mathlib List.dedup keeps last occurrence
});

test("SQL: Query.simplify and all REWRITE_RULES verified + unsound counterexamples caught", () => {
  const S = SQL.DEFAULT_SCHEMA;
  // Every preset parses, simplifies cleanly, and satisfies Query.equiv_simplify (.ordered)!
  for (const p of SQL.PRESETS) {
    const q = SQL.parseSQL(S, p.sql);
    const qs = SQL.simplifyQuery(S, q);
    const cex = SQL.findCounterexample(S, q, qs, "ordered");
    assert.equal(cex.found, false, `Query.simplify broke ordered equiv on preset ${p.id}`);
  }
  // Unsafe WHERE merge must be blocked by divSafe in Query.simplify!
  const qUnsafe = SQL.parseSQL(S, "SELECT * FROM (SELECT * FROM emp WHERE dept <> 0) WHERE 10 / dept > 2");
  const qUnsafeSimp = SQL.simplifyQuery(S, qUnsafe);
  assert.equal(SQL.findCounterexample(S, qUnsafe, qUnsafeSimp, "ordered").found, false);

  // Every sound rule in REWRITE_RULES has 0 counterexamples; every unsound rule finds one!
  for (const rule of SQL.REWRITE_RULES) {
    const q1 = SQL.parseSQL(S, rule.beforeSql);
    const q2 = SQL.parseSQL(S, rule.afterSql);
    const cex = SQL.findCounterexample(S, q1, q2, rule.level);
    if (rule.sound) {
      assert.equal(cex.found, false, `Sound rule ${rule.id} had unexpected counterexample`);
    } else {
      assert.equal(cex.found, true, `Unsound rule ${rule.id} failed to produce a counterexample`);
      // Double-check the returned witness really distinguishes q1 and q2!
      assert.equal(SQL.dbConforms(S, cex.db), true);
      assert.equal(
        SQL.relAt(rule.level, SQL.evalQuery(S, cex.db, q1), SQL.evalQuery(S, cex.db, q2)),
        false
      );
    }
  }
});

// ============================================================================================
// 2. Reductions Engine — 3SAT ↔ k-Clique ↔ IndependentSet ↔ VertexCover & TM Encodings
// ============================================================================================

test("Reductions: exact Turing.MultiTapeTM bit encodings match NPCompleteness guide", () => {
  assert.deepEqual(Red.encNat(0), []);
  assert.deepEqual(Red.encNat(5), [true, false, true]);
  assert.deepEqual(
    Red.encPair(Red.encNat, Red.encBool)([5, true]),
    [true, true, true, false, true, true, false, true]
  );
  // frame / unframe round-trip + injectivity of Nat.pair
  for (let a = 0; a < 10; a++) {
    for (let b = 0; b < 10; b++) {
      assert.deepEqual(Red.natUnpair(Red.natPair(a, b)), [a, b]);
    }
    const w = Red.encNat(a);
    const fr = Red.frame(w);
    assert.equal(fr.length, 2 * w.length + 1);
    const uf = Red.unframe(fr.concat([true, false, true]));
    assert.deepEqual(uf.word, w);
    assert.equal(uf.next, fr.length);
  }
  // Exact bit-length shortcut equals materialized bit array length
  const phi = Red.parseFormula(Red.PRESETS[0].formula);
  const red = Red.compileReduction(phi);
  assert.equal(Red.encSizedGraph(red.indepInst).length, red.encoding.indepLen);
  assert.equal(Red.encSizedGraph(red.cliqueInst).length, red.encoding.cliqueLen);
  assert.equal(Red.encSizedGraph(red.vcInst).length, red.encoding.vcLen);
});

test("Reductions: exhaustive forward & backward soundness across 3-CNFs and all vertex subsets", () => {
  // Check all presets plus systematic SAT & UNSAT formulas (including unit and duplicate-lit clauses)
  const extraFormulas = [
    "(x1)",
    "(x1) ∧ (¬x1)",
    "(x1 ∨ x2 ∨ x3) ∧ (¬x1 ∨ x2) ∧ (¬x2 ∨ x3) ∧ (¬x3)",
    "(x1 ∨ ¬x1) ∧ (x2 ∨ ¬x3) ∧ (¬x2 ∨ x3)",
    "(x1 ∨ x2) ∧ (¬x1 ∨ x2) ∧ (x1 ∨ ¬x2) ∧ (¬x1 ∨ ¬x2)",
    "(x1 ∨ x2 ∨ x3) ∧ (¬x1 ∨ ¬x2 ∨ ¬x3)",
  ];
  const all = Red.PRESETS.map((p) => p.formula).concat(extraFormulas);

  for (const fStr of all) {
    const phi = Red.parseFormula(fStr);
    const red = Red.compileReduction(phi);
    const opt = Red.analyzeOptimum(red);

    // Exhaustively check EVERY subset S ⊆ V (when |V| <= 12) for exact clique / IS / VC / SAT equivalence!
    if (red.n <= 12) {
      let maxFoundClique = 0;
      let minFoundVC = Infinity;
      const total = 1 << red.n;
      for (let mask = 0; mask < total; mask++) {
        const sel = [];
        for (let i = 0; i < red.n; i++) if ((mask >> i) & 1) sel.push(i);
        const chk = Red.verifySelection(red, sel);
        // Clique in G_Clique iff complement V \ S is a valid vertex cover of G_IS
        assert.equal(chk.isClique, chk.isValidCover);
        if (chk.isClique) {
          if (sel.length > maxFoundClique) maxFoundClique = sel.length;
          if (chk.cover.length < minFoundVC) minFoundVC = chk.cover.length;
          // SAT.exists_card_add_countUnsat_le: |S| <= satCount(extractedAssignment)!
          assert.ok(sel.length <= chk.satCount);
          if (sel.length === red.k) {
            assert.equal(chk.isKClique, true);
            assert.equal(chk.isTargetCover, true);
            assert.equal(Red.evalCNF(chk.extractedAssignment, phi), true);
            assert.equal(opt.satisfiable, true);
          }
        }
      }
      // SAT.le_indepNum_toIndependentSet_iff & Graph.vertexCoverNum_eq_card_sub_indepNum
      assert.equal(maxFoundClique, opt.maxClique);
      assert.equal(minFoundVC, red.n - opt.maxClique);
      assert.equal(maxFoundClique === red.k, opt.satisfiable);
      assert.equal(minFoundVC <= red.vcTarget, opt.satisfiable);
    }

    // Forward witness completeness when satisfiable
    if (opt.satisfiable) {
      const fw = Red.witnessFromAssignment(red, opt.bestSigma);
      assert.equal(fw.isFullWitness, true);
      const chk = Red.verifySelection(red, fw.cliqueIndices);
      assert.equal(chk.isKClique, true);
      assert.equal(chk.isTargetCover, true);
      assert.equal(Red.evalCNF(chk.extractedAssignment, phi), true);
    }
  }
});

// ============================================================================================
// 3. CDCL + Independent LRAT Checker — Soundness, Presets, Random 3-CNFs, and Tampering
// ============================================================================================

test("SAT/LRAT: every curated preset solves and passes independent model or LRAT verification", () => {
  const expected = {
    "php-3-2": "UNSAT",
    "k4-3col": "UNSAT",
    "petersen-3col": "SAT",
    "tseitin-k4": "UNSAT",
    "php-4-3": "UNSAT",
    "logic-puzzle": "SAT",
  };
  let sawDeletion = false;
  for (const p of SAT.PRESETS) {
    const cnf = SAT.parseDIMACS(p.dimacs);
    const res = SAT.solveCDCL(cnf, { deleteThreshold: 4 });
    assert.equal(res.status, expected[p.id], `Preset ${p.id} wrong status`);
    if (res.status === "SAT") {
      const mc = SAT.verifyModel(cnf.clauses, res.model);
      assert.equal(mc.valid, true, `Preset ${p.id} invalid SAT model`);
    } else {
      // Round-trip through LRAT text serialization & parseLRAT, then verify independently!
      const parsedActions = SAT.parseLRAT(res.lratText);
      if (parsedActions.some((a) => a.kind === "del")) sawDeletion = true;
      const verdict = SAT.checkLRAT(cnf, parsedActions);
      assert.equal(verdict.accepted, true, `Preset ${p.id} LRAT rejected: ${verdict.reason}`);

      // Every tamper function MUST cause the independent LRAT checker to reject!
      for (const [label, fn] of [
        ["dropHint", SAT.tamperDropHint],
        ["strengthenClause", SAT.tamperStrengthenClause],
        ["prematureDelete", SAT.tamperPrematureDelete],
      ]) {
        const tampered = fn(res.lratText);
        const tv = SAT.checkLRAT(cnf, SAT.parseLRAT(tampered));
        assert.equal(tv.accepted, false, `Tampered (${label}) LRAT wrongly accepted on ${p.id}`);
      }
    }
  }
  assert.equal(sawDeletion, true, "Expected PHP(4,3) to exercise certified LRAT deletion steps");
});

test("SAT/LRAT: differential check across 60 random 3-CNFs + edge cases (level-0 units, tautologies)", () => {
  // Deterministic PRNG for 60 random 3-CNFs around the phase transition (6 vars, 26 clauses)
  let s = 1234567;
  const rand = () => { s = (Math.imul(s, 1664525) + 1013904223) >>> 0; return s / 4294967296; };
  let satN = 0, unsatN = 0;

  for (let t = 0; t < 60; t++) {
    const nVars = 6, nClauses = 22 + (t % 10);
    const clauses = [];
    // Inject unit clauses in half the trials to exercise level-0 hint collection thoroughly!
    if (t % 2 === 0) clauses.push([rand() < 0.5 ? 1 : -1]);
    for (let c = 0; c < nClauses; c++) {
      const lits = [];
      for (let k = 0; k < 3; k++) {
        const v = 1 + Math.floor(rand() * nVars);
        lits.push(rand() < 0.5 ? v : -v);
      }
      clauses.push(lits);
    }
    const cnf = { numVars: nVars, clauses };
    const res = SAT.solveCDCL(cnf, { deleteThreshold: 4 });

    // Brute-force truth table oracle on 6 variables!
    let bruteSat = false;
    for (let mask = 0; mask < (1 << nVars); mask++) {
      const ok = clauses.every((cl) =>
        cl.some((l) => Boolean((mask >> (Math.abs(l) - 1)) & 1) === (l > 0)));
      if (ok) { bruteSat = true; break; }
    }
    assert.equal(res.status === "SAT", bruteSat, `Trial ${t}: CDCL disagreed with truth table`);
    if (res.status === "SAT") {
      satN++;
      assert.equal(SAT.verifyModel(clauses, res.model).valid, true);
    } else {
      unsatN++;
      const chk = SAT.checkLRAT(cnf, SAT.parseLRAT(res.lratText));
      assert.equal(chk.accepted, true, `Trial ${t} LRAT failed: ${chk.reason}`);
    }
  }
  assert.ok(satN > 10 && unsatN > 10, "Random suite should hit both SAT and UNSAT instances");

  // LRATFast tautological-clause corner case: adding (x1 ∨ ¬x1) marks both polarities false!
  const satFormula = SAT.parseDIMACS("p cnf 2 2\n1 2 0\n-1 2 0");
  const bogusProof = SAT.parseLRAT("3 1 -1 0 1 0\n4 0 1 2 0");
  assert.equal(SAT.checkLRAT(satFormula, bogusProof).accepted, false);
  // Empty certificate must be rejected
  assert.equal(SAT.checkLRAT(satFormula, []).accepted, false);
});

// ============================================================================================
// 4. Count-Min Sketch — Guide Example, No-Underestimation, Merge Homomorphism, Markov Bound
// ============================================================================================

test("Streaming: exact Streaming.lean guide example, no underestimation, merge, and joinSize", () => {
  // Exact guide example: [(0, 2), (1, 3), (2, 5)] -> [[7, 3], [5, 5]], estimates [5, 3, 5, 3]
  const gBank = CM.makeHashBank(2, 2, 1, "guide");
  const gStream = CM.parseStream("0:2, 1:3, 2:5");
  const gTbl = CM.run(2, 2, gBank.hash, gStream);
  assert.deepEqual(gTbl, [[7, 3], [5, 5]]);
  assert.deepEqual(["0", "1", "2", "3"].map((x) => CM.estimate(gBank.hash, gTbl, x)), [5, 3, 5, 3]);
  // Merge law from guide: merge (run [(0,2)]) (run [(1,3),(2,5)]) == run exampleStream
  assert.equal(
    CM.tableEq(
      CM.merge(CM.run(2, 2, gBank.hash, [["0", 2]]), CM.run(2, 2, gBank.hash, [["1", 3], ["2", 5]])),
      gTbl
    ),
    true
  );

  // Check invariants across all presets and widths (power-of-2 indexedHash & non-power-of-2 prime)
  for (const w of [1, 2, 4, 5, 8, 12, 16]) {
    for (const d of [1, 3, 5]) {
      const bank = CM.makeHashBank(d, w, 99 + w * 7 + d);
      assert.equal(bank.isFormalizedMatrix, CM.isPowerOfTwo(w));
      const s = CM.parseStream(CM.PRESETS[0].stream);
      const tbl = CM.run(d, w, bank.hash, s);
      const M = CM.mass(s);
      // Every cell equals exact bucket sum and is <= mass
      for (let r = 0; r < d; r++) {
        let rowSum = 0;
        for (let b = 0; b < w; b++) {
          assert.equal(tbl[r][b], CM.bucket((u) => bank.hash(r, u), s, b));
          assert.ok(tbl[r][b] <= M);
          rowSum += tbl[r][b];
        }
        assert.equal(rowSum, M);
      }
      // bucket_hash_eq_frequency_add_noise & frequency_le_estimate_run
      for (const x of CM.distinctItems(s, ["unseen_token"])) {
        const f = CM.frequency(s, x);
        const est = CM.estimate(bank.hash, tbl, x);
        assert.ok(f <= est);
        for (const row of CM.rowBreakdown(bank.hash, tbl, s, x)) {
          assert.equal(row.counter, row.freq + row.noise);
        }
      }
      // run_append across every split point
      for (let cut = 0; cut <= s.length; cut += 3) {
        const m = CM.merge(
          CM.run(d, w, bank.hash, s.slice(0, cut)),
          CM.run(d, w, bank.hash, s.slice(cut))
        );
        assert.equal(CM.tableEq(m, tbl), true);
      }
      // Sketch join inner product >= exact joinSize
      const s2 = CM.parseStream(CM.PRESETS[0].secondStream);
      const t2 = CM.run(d, w, bank.hash, s2);
      assert.ok(CM.exactJoinSize(s, s2) <= CM.sketchJoinEstimate(tbl, t2));
    }
  }

  // Probabilistic Markov bound check on GF(2) indexedHash (w=8, d=3: delta_two = 1/8 = 0.125)
  const s = CM.parseStream(CM.PRESETS[0].stream);
  const mc = CM.sampleErrorRate(3, 8, s, "cache", 400, 2026);
  assert.ok(mc.rateTwo <= mc.boundTwo + 0.04, `Empirical ${mc.rateTwo} exceeded bound ${mc.boundTwo}`);
  assert.ok(mc.rateEuler <= mc.boundEuler + 0.04);
});

// ============================================================================================
// 5. Gale–Shapley Stable Matching — Stability, Invariant, Proposer/Receiver Optimality, Bound
// ============================================================================================

test("Matching: presets, Inv preservation, proposer/receiver optimality, tight n²-n+1, random markets", () => {
  // Verify tight n²-n+1 = 13 proposal preset!
  const worst = GS.PRESETS.find((p) => p.id === "worst-case-proposals").inst;
  const wRun = GS.runDeferredAcceptance(worst);
  assert.equal(wRun.proposals, 13);
  assert.equal(wRun.maxProposals, 13);
  assert.equal(wRun.rejections, 9);
  assert.equal(wRun.stability.isStable, true);

  // Verify lattice-gap preset has multiple stable matchings with μ_P ≠ μ_R
  const gap = GS.PRESETS.find((p) => p.id === "lattice-gap").inst;
  const gapStable = GS.allStableMatchings(gap);
  assert.ok(gapStable.length >= 3);
  assert.equal(GS.permEq(GS.runDeferredAcceptance(gap).matching, GS.receiverDeferredAcceptance(gap).matching), false);

  // Verify unique-core preset has exactly 1 stable matching and any 2-swap creates a blocking pair!
  const uniq = GS.PRESETS.find((p) => p.id === "unique-core").inst;
  const uStable = GS.allStableMatchings(uniq);
  assert.equal(uStable.length, 1);
  const swapped = uStable[0].slice();
  [swapped[0], swapped[1]] = [swapped[1], swapped[0]];
  assert.equal(GS.inspectAllPairs(uniq, swapped).isStable, false);
  assert.ok(GS.inspectAllPairs(uniq, swapped).blocking.length >= 1);

  // Test all presets + 50 random markets of sizes n = 1..5 against ALL stable matchings!
  let seed = 98765;
  const rnd = () => { seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0; return seed / 4294967296; };
  const randPerm = (n) => {
    const a = Array.from({ length: n }, (_, i) => i);
    for (let i = n - 1; i > 0; i--) {
      const j = Math.floor(rnd() * (i + 1));
      [a[i], a[j]] = [a[j], a[i]];
    }
    return a;
  };

  const instances = GS.PRESETS.map((p) => p.inst);
  for (let t = 0; t < 50; t++) {
    const n = 1 + (t % 5);
    instances.push({
      n,
      propPref: Array.from({ length: n }, () => randPerm(n)),
      recvPref: Array.from({ length: n }, () => randPerm(n)),
    });
  }

  for (const inst of instances) {
    const pRun = GS.runDeferredAcceptance(inst);
    const rRun = GS.receiverDeferredAcceptance(inst);
    // Invariant holds on EVERY single frame!
    for (const fr of pRun.frames) assert.equal(fr.inv.holds, true);
    // Proposal & rejection bounds
    assert.ok(pRun.rejections <= (inst.n - 1) * (inst.n - 1));
    assert.ok(pRun.proposals <= inst.n * inst.n - inst.n + 1);
    // Output is a valid bijection and stable
    assert.equal(GS.isPermutation(pRun.matching, inst.n), true);
    assert.equal(pRun.stability.isStable, true);
    assert.equal(rRun.stability.isStable, true);

    // Exhaustive optimality check against every stable matching ν:
    // propRank(μ_P) <= propRank(ν) <= propRank(μ_R), and recvRank(μ_R) <= recvRank(ν) <= recvRank(μ_P)!
    const all = GS.allStableMatchings(inst);
    assert.ok(all.length >= 1);
    const invP = GS.invertPerm(pRun.matching);
    const invR = GS.invertPerm(rRun.matching);
    for (const nu of all) {
      const invNu = GS.invertPerm(nu);
      for (let p = 0; p < inst.n; p++) {
        assert.ok(GS.propRank(inst, p, pRun.matching[p]) <= GS.propRank(inst, p, nu[p]));
        assert.ok(GS.propRank(inst, p, nu[p]) <= GS.propRank(inst, p, rRun.matching[p]));
      }
      for (let r = 0; r < inst.n; r++) {
        assert.ok(GS.recvRank(inst, r, invR[r]) <= GS.recvRank(inst, r, invNu[r]));
        assert.ok(GS.recvRank(inst, r, invNu[r]) <= GS.recvRank(inst, r, invP[r]));
      }
    }
  }
});

// ============================================================================================
// 6. Lean 4 Web Snippets — URL encoding & completeness
// ============================================================================================

test("Snippets: all 5 labs have self-contained Lean 4 Web snippets with valid encoded URLs", () => {
  for (const lab of ["sql", "reductions", "sat", "streaming", "matching"]) {
    const code = Snip.SNIPPETS[lab];
    assert.equal(typeof code, "string");
    assert.ok(code.length > 200);
    assert.ok(!code.includes("sorry"), `Snippet ${lab} must not contain sorry`);
    assert.ok(!/^import\s/m.test(code), `Snippet ${lab} must be self-contained for live.lean-lang.org`);
    const url = Snip.leanWebUrl(code);
    assert.ok(url.startsWith("https://live.lean-lang.org/#code="));
    assert.equal(decodeURIComponent(url.slice("https://live.lean-lang.org/#code=".length)), code);
  }
});

// ============================================================================================
// 7. UI Controller Mount & Preset Rendering Smoke Check (DOM stub, zero external deps)
// ============================================================================================

test("UI mount: all 5 labs and all 29 presets render cleanly without errors or undefined leaks", () => {
  function makeStubContainer() {
    let html = "";
    return {
      get innerHTML() { return html; },
      set innerHTML(v) { html = String(v); },
      querySelectorAll() { return []; },
      querySelector() {
        return {
          value: "", selectionStart: 0, selectionEnd: 0,
          focus() {}, setSelectionRange() {},
        };
      },
    };
  }
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) =>
    ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const hashLog = [];
  const ctx = {
    meta: { sha: "7c6e4e4f6b", time: 0, repoUrl: "https://github.com/cslib-community/cslib-frontier", apiRoot: "../", guideRoot: "../guide/" },
    esc,
    apiLink: (mod, decl, label) => `<a href="../${mod}.html#${encodeURIComponent(decl)}">${esc(label)}</a>`,
    guideLink: (ch, label) => `<a href="../guide/${ch}">${esc(label)}</a>`,
    copyText() {},
    leanWebUrl: Snip.leanWebUrl,
    snippets: Snip.SNIPPETS,
    setPresetHash: (lab, preset) => hashLog.push([lab, preset]),
  };

  let totalPresets = 0;
  for (const [id, mod] of [
    ["sql", SQL], ["reductions", Red], ["sat", SAT], ["streaming", CM], ["matching", GS],
  ]) {
    const box = makeStubContainer();
    const ctrl = mod.mount(box, ctx);
    for (const preset of ctrl.presets) {
      totalPresets++;
      ctrl.selectPreset(preset.id);
      assert.ok(box.innerHTML.length > 500, `${id}/${preset.id} rendered unexpectedly small HTML`);
      assert.ok(!box.innerHTML.includes("undefined"), `${id}/${preset.id} leaked 'undefined' into HTML`);
      assert.ok(!box.innerHTML.includes("NaN"), `${id}/${preset.id} leaked 'NaN' into HTML`);
      assert.ok(box.innerHTML.includes("https://live.lean-lang.org/#code="),
        `${id}/${preset.id} missing Lean 4 Web link`);
      assert.ok(box.innerHTML.includes("../CslibFrontier/"),
        `${id}/${preset.id} missing CslibFrontier API link`);
    }
  }
  assert.ok(totalPresets >= 25);

  // Also check SQL buildLeanEvalSnippet on every SQL preset
  for (const p of SQL.PRESETS) {
    const q = SQL.parseSQL(SQL.DEFAULT_SCHEMA, p.sql);
    const lean = SQL.buildLeanEvalSnippet(SQL.DEFAULT_SCHEMA, p.db(), p.sql, q);
    assert.ok(lean.includes("import CslibFrontier.Languages.SQL.Simplify"));
    assert.ok(!lean.includes("sorry"));
  }
});

// ============================================================================================
// 8. Adversarial Regression Suite (PR #9574 review edge cases)
// ============================================================================================

test("Regression (SAT): no float64 aliasing above 2^52 and exact Map clause IDs above 2^32", () => {
  const bigSafe = 4503599627370497; // 2^52 + 1: 2*(l-1)+1 = 2^53 + 1 overflows float64!
  assert.notEqual(SAT.litIdx(bigSafe), SAT.litIdx(-bigSafe));
  assert.equal(SAT.litIdx(bigSafe), 9007199254740993n);
  assert.equal(SAT.litIdx(-bigSafe), 9007199254740992n);

  // Satisfiable single-literal formula must NOT be refuted by repeated hint [1, 1]
  const r1 = SAT.checkLRAT({ numVars: bigSafe, clauses: [[bigSafe]] }, [
    { kind: "addEmpty", id: 2, hints: [1, 1] },
  ]);
  assert.equal(r1.accepted, false);

  // UI parseLRAT bogus RUP proof using 2^52 + 1 and 24-digit BigInt literals must be rejected
  const satCnf = SAT.parseDIMACS("p cnf 2 2\n1 2 0\n-1 2 0");
  const bogus52 = SAT.parseLRAT("2 1 4503599627370497 0 1 0\n3 1 0 2 2 0\n4 0 3 2 0");
  assert.equal(SAT.checkLRAT(satCnf, bogus52).accepted, false);
  const bogusBig = SAT.parseLRAT(
    "2 2 999999999999999999999999 0 1 2 0\n3 2 0 2 2 0"
  );
  assert.equal(SAT.checkLRAT(satCnf, bogusBig).accepted, false);

  // Clause IDs >= 2^32 (and > 2^53) work in O(1) for valid proofs and track deletions accurately
  const php = SAT.parseDIMACS(SAT.genPHP(3, 2));
  const hiProof = SAT.parseLRAT(
    "5000000000 -2 0 7 2 6 3 8 0\n" +
    "100000000000000000000 0 5000000000 1 4 2 5 3 9 0"
  );
  assert.equal(SAT.checkLRAT(php, hiProof).accepted, true);

  const hiDeleted = SAT.parseLRAT(
    "5000000000 -2 0 7 2 6 3 8 0\n" +
    "5000000000 d 5000000000 0\n" +
    "5000000001 0 5000000000 1 4 2 5 3 9 0"
  );
  const delRes = SAT.checkLRAT(php, hiDeleted);
  assert.equal(delRes.accepted, false);
  assert.match(delRes.reason, /already deleted/);

  // Programmatic unsafe JS float (>= 2^53) throws RangeError instead of silently aliasing
  assert.throws(() => SAT.litIdx(9007199254740992), RangeError);
  assert.throws(() => SAT.parseLRAT("1 " + "9".repeat(35) + " 0 1 0"), /digit limit/);
  assert.throws(() => SAT.parseDIMACS("p cnf 1 1\n" + "9".repeat(12) + " 0"), /limit/);
});

test("Regression (SQL): ill-typed equijoin guard, alias round-trip, NULL inference, caps", () => {
  const S = SQL.DEFAULT_SCHEMA;
  const D = SQL.defaultDb();

  // 1. Ill-typed equijoin fails with typeMismatch and emits NO equijoin certificate
  const badJoin = SQL.parseSQL(S, "SELECT * FROM emp JOIN dept ON emp.dept = dept.title");
  const badTrace = SQL.evalQueryWithTrace(S, D, badJoin);
  assert.deepEqual(badTrace.result, { ok: false, err: "typeMismatch" });
  assert.equal(badTrace.joinInfo, null);

  // Valid equijoin with outer WHERE flags hasOuterFilterOrDistinct
  const filtJoin = SQL.parseSQL(S, "SELECT * FROM emp JOIN dept ON emp.dept = dept.id WHERE emp.name = 'ann'");
  const fjInfo = SQL.inspectEquijoin(S, D, filtJoin);
  assert.equal(fjInfo.joinSizeNonNull, 6);
  assert.equal(fjInfo.sameKeyType, true);
  assert.equal(fjInfo.bothTables, true);
  assert.equal(fjInfo.hasOuterFilterOrDistinct, true);

  // Ill-typed equijoin that succeeds because left side is empty: sameKeyType is false
  const emptyIllJoin = SQL.parseSQL(
    S, "SELECT * FROM (SELECT * FROM emp WHERE FALSE) s JOIN dept ON s.dept = dept.title"
  );
  const eijInfo = SQL.inspectEquijoin(S, D, emptyIllJoin);
  assert.equal(eijInfo.joinSizeNonNull, 0);
  assert.equal(eijInfo.sameKeyType, false);

  // 2. formatQuery & simplifyQuery round-trip on self-joins, 3-way joins, #0, and -(-x)
  const roundTripCases = [
    "SELECT e1.name, e2.name, e1.dept FROM emp e1 JOIN emp e2 ON e1.dept = e2.dept",
    "SELECT * FROM emp e1 JOIN emp e2 ON e1.dept = e2.dept WHERE e1.name = 'ann'",
    "SELECT e1.name, e2.name FROM emp e1 JOIN emp e2 ON NOT (e1.dept <> e2.dept)",
    "SELECT * FROM emp JOIN dept d1 ON emp.dept = d1.id JOIN dept d2 ON d1.id = d2.id",
    "SELECT * FROM emp JOIN (SELECT * FROM dept d1 JOIN dept d2 ON d1.id = d2.id) s ON emp.dept = #2",
    "SELECT * FROM (SELECT 10 / dept FROM emp) WHERE NOT (#0 <> 1)",
    "SELECT * FROM (SELECT e1.name, e2.name FROM emp e1 JOIN emp e2 ON e1.dept = e2.dept) WHERE #0 = 'ann'",
    "SELECT -(-dept) FROM emp",
    "SELECT -(-5) FROM emp",
  ];
  for (const sql of roundTripCases) {
    const q = SQL.parseSQL(S, sql);
    const fmt = SQL.formatQuery(S, q);
    assert.ok(!fmt.includes("--"), `Formatted SQL created a line comment: ${fmt}`);
    const qReparsed = SQL.parseSQL(S, fmt);
    assert.equal(
      SQL.relAt("ordered", SQL.evalQuery(S, D, q), SQL.evalQuery(S, D, qReparsed)),
      true,
      `Round-trip mismatch on: ${sql} -> ${fmt}`
    );
    const qSimp = SQL.simplifyQuery(S, q);
    const fmtSimp = SQL.formatQuery(S, qSimp);
    assert.ok(!fmtSimp.includes("--"), `Simplified SQL created a line comment: ${fmtSimp}`);
    const qSimpReparsed = SQL.parseSQL(S, fmtSimp);
    assert.equal(
      SQL.relAt("ordered", SQL.evalQuery(S, D, q), SQL.evalQuery(S, D, qSimpReparsed)),
      true,
      `Simplified round-trip mismatch on: ${sql} -> ${fmtSimp}`
    );
  }

  // Alias shadows base table name
  assert.throws(() => SQL.parseSQL(S, "SELECT emp.name FROM emp e1"), /Unknown column/);
  assert.doesNotThrow(() =>
    SQL.parseSQL(S, "SELECT emp.name, e2.name FROM emp JOIN emp e2 ON emp.dept = e2.dept")
  );

  // Prototype-sensitive column names
  const protoSchema = { t: [{ name: "constructor", type: "int" }, { name: "toString", type: "text" }] };
  const pq = SQL.parseSQL(protoSchema, "SELECT constructor, toString FROM t WHERE constructor = 1");
  assert.deepEqual(SQL.queryTypeOf(protoSchema, pq), ["int", "text"]);

  // 3. Contextual NULL type inference
  const nullTypedCases = [
    ["SELECT * FROM emp WHERE name = NULL", ["text", "int"]],
    ["SELECT * FROM emp WHERE NULL = name", ["text", "int"]],
    ["SELECT name || NULL FROM emp", ["text"]],
    ["SELECT NULL || name FROM emp", ["text"]],
    ["SELECT * FROM emp WHERE NULL", ["text", "int"]],
    ["SELECT CASE WHEN dept = 1 THEN name ELSE NULL END FROM emp", ["text"]],
    ["SELECT CASE WHEN dept = 1 THEN NULL ELSE name END FROM emp", ["text"]],
    ["SELECT name FROM emp UNION ALL SELECT NULL FROM dept", ["text"]],
    ["SELECT NULL FROM emp UNION ALL SELECT title FROM dept", ["text"]],
    ["SELECT * FROM emp WHERE NULL IN ('ann', 'bob')", ["text", "int"]],
    ["SELECT * FROM (SELECT NULL AS x FROM emp) WHERE x = 'ann'", ["text"]],
  ];
  for (const [sql, expectedTypes] of nullTypedCases) {
    const q = SQL.parseSQL(S, sql);
    assert.deepEqual(SQL.queryTypeOf(S, q), expectedTypes, `NULL typing failed on: ${sql}`);
  }
  // Type-guarded simplify rule fires on `(name = NULL) AND TRUE`
  const qNullAndTrue = SQL.parseSQL(S, "SELECT * FROM emp WHERE (name = NULL) AND TRUE");
  const simpNull = SQL.formatQuery(S, SQL.simplifyQuery(S, qNullAndTrue));
  assert.equal(simpNull, "SELECT * FROM emp WHERE name = NULL");

  // 4. Multiline SQL comment & error expectation in buildLeanEvalSnippet
  const mlSql = "SELECT dept / 0\nFROM emp\nWHERE name = 'ann'";
  const mlLean = SQL.buildLeanEvalSnippet(S, D, mlSql, SQL.parseSQL(S, mlSql));
  assert.ok(mlLean.includes("-- SQL: SELECT dept / 0\n--      FROM emp\n--      WHERE name = 'ann'"));
  assert.ok(mlLean.includes("by decide"));
  assert.ok(!mlLean.includes(":= rfl"));

  // 5. Sandbox row cap on explosive CROSS JOIN
  const bigCross = SQL.parseSQL(
    S, "SELECT * FROM emp e1 CROSS JOIN emp e2 CROSS JOIN emp e3 CROSS JOIN emp e4 CROSS JOIN emp e5 CROSS JOIN emp e6 CROSS JOIN emp e7"
  );
  const capRes = SQL.evalQueryWithTrace(S, D, bigCross);
  assert.equal(capRes.result.ok, false);
  assert.equal(capRes.result.sandboxLimit, true);
});

test("Regression (Streaming): injective token encoding ('a' vs '98', '01' vs '1') and weight cap", () => {
  // Exact review reproducers: "a" vs "98", "01" vs "1", "a" vs "a\0"
  for (const [streamStr, q] of [
    ["a:100, 98:1", "98"],
    ["01:100, 1:1", "1"],
    ["abc:100, abc\x00:1", "abc\x00"],
  ]) {
    const stream = streamStr.includes("\x00")
      ? [["abc", 100], ["abc\x00", 1]]
      : CM.parseStream(streamStr);
    // Power-of-two w = 8 (formalized GF(2) indexedHash): Pr[est > f + (e/w)M] <= e^(-4) ≈ 0.0183
    const mcPow2 = CM.sampleErrorRate(4, 8, stream, q, 400, 31415);
    assert.ok(
      mcPow2.rateEuler <= mcPow2.boundEuler + 0.025,
      `GF(2) indexedHash pre-collision on ${q}: rate ${mcPow2.rateEuler} > bound ${mcPow2.boundEuler}`
    );
    // Non-power-of-two w = 5 (Carter-Wegman mod M_2203): single-row collision rate ~ 1/5 = 0.20
    const mcPrime = CM.sampleErrorRate(1, 5, stream, q, 400, 27182);
    assert.ok(
      mcPrime.rateTwo <= 0.27,
      `Carter-Wegman pre-collision on ${q}: single-row collision rate ${mcPrime.rateTwo}`
    );
  }

  // Order-independence of lazy indexedHash column extension
  const b1 = CM.makeHashBank(3, 8, 777);
  const b2 = CM.makeHashBank(3, 8, 777);
  b1.hash(0, "a_very_long_token_extending_matrix_columns_past_sixteen_words");
  for (let r = 0; r < 3; r++) {
    assert.equal(b1.hash(r, "short"), b2.hash(r, "short"));
    assert.equal(
      b1.hash(r, "a_very_long_token_extending_matrix_columns_past_sixteen_words"),
      b2.hash(r, "a_very_long_token_extending_matrix_columns_past_sixteen_words")
    );
  }

  // Huge weight overflow rejected cleanly instead of leaking Infinity/NaN
  assert.throws(() => CM.parseStream("a:" + "9".repeat(310)), /exceeds sandbox limit/);
  assert.throws(() => CM.update(() => 0, CM.zero(1, 2), ["a", Infinity]), RangeError);
});

test("Regression (Exports & Polish): dead exports removed, matching swap/escape & hash decode", () => {
  // Verify removed zero-caller helpers
  assert.equal("exprEq" in SQL, false);
  assert.equal("exprRename" in SQL, false);
  assert.equal("eqCols" in SQL.E, false);
  assert.equal(SQL.REWRITE_RULES.some((r) => "secondaryTheorem" in r || "secondaryModule" in r), false);
  assert.equal("formatFormula" in Red, false);
  assert.equal("litPol" in SAT, false);
  assert.equal("get" in CM, false);
  assert.equal("formatStream" in CM, false);
  assert.equal("itemToCode" in CM, false);

  // Matching residency preset cites Incentives.lean (not RothImpossibility.lean)
  const resPreset = GS.PRESETS.find((p) => p.id === "residency");
  assert.ok(resPreset.blurb.includes("Incentives.lean"));
  assert.ok(!resPreset.blurb.includes("RothImpossibility.lean"));

  // Matching UI: suppress proposer swap clicks during non-final receiver-proposing steps
  const handlers = new Map();
  let gsHtml = "";
  const gsBox = {
    get innerHTML() { return gsHtml; },
    set innerHTML(v) { gsHtml = String(v); handlers.clear(); },
    querySelectorAll(sel) {
      if (sel === "[data-side]") {
        const b = { dataset: { side: "receiver" }, set onclick(fn) { handlers.set("recv", fn); } };
        return [b];
      }
      return [];
    },
    querySelector(sel) {
      return { set onclick(fn) { handlers.set(sel, fn); }, set oninput(_) {} };
    },
  };
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) =>
    ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const uiCtx = {
    meta: { sha: "main", time: 0, repoUrl: "https://github.com/cslib-community/cslib-frontier", apiRoot: "../", guideRoot: "../guide/" },
    esc,
    apiLink: (m, d, l) => `<a href="../${m}.html#${encodeURIComponent(d)}">${esc(l)}</a>`,
    guideLink: (c, l) => `<a href="../guide/${c}">${esc(l)}</a>`,
    copyText() {},
    leanWebUrl: Snip.leanWebUrl,
    snippets: Snip.SNIPPETS,
    setPresetHash() {},
  };
  const gsCtrl = GS.mount(gsBox, uiCtx);
  gsCtrl.selectPreset("residency");
  assert.ok(gsHtml.includes("data-swap-p="), "Final frame should allow proposer swap");
  handlers.get("recv")();
  handlers.get("#gs-first")();
  assert.ok(!gsHtml.includes("data-swap-p="), "Non-final receiver step must not bind proposer swap");
  handlers.get("#gs-end")();
  assert.ok(gsHtml.includes("data-swap-p="), "Receiver final frame restores proposer swap");

  // SQL UI: ill-typed join hides joinSize card; 256-row CROSS JOIN truncates rendered <tr> rows
  const sqlHandlers = new Map();
  let sqlHtml = "";
  const sqlBox = {
    get innerHTML() { return sqlHtml; },
    set innerHTML(v) { sqlHtml = String(v); sqlHandlers.clear(); },
    querySelectorAll(sel) {
      if (sel === "[data-q]") {
        return [
          { dataset: { q: "SELECT * FROM emp JOIN dept ON emp.dept = dept.title" },
            set onclick(fn) { sqlHandlers.set("badJoin", fn); } },
          { dataset: { q: "SELECT * FROM emp e1 CROSS JOIN emp e2 CROSS JOIN emp e3 CROSS JOIN emp e4" },
            set onclick(fn) { sqlHandlers.set("cross256", fn); } },
        ];
      }
      return [];
    },
    querySelector() { return { value: "", set onclick(_) {}, set onchange(_) {}, set oninput(_) {} }; },
  };
  SQL.mount(sqlBox, uiCtx).render();
  sqlHandlers.get("badJoin")();
  assert.ok(sqlHtml.includes("EvalError.typeMismatch"));
  assert.ok(!sqlHtml.includes("Equijoin Row-Count Certificate"));
  sqlHandlers.get("cross256")();
  assert.ok(sqlHtml.includes("<b>256</b> result rows"));
  assert.ok(sqlHtml.includes(`Showing first ${SQL.MAX_RENDER_ROWS} of 256`));

  // SAT UI cites checkLRUP / not_satisfiable_of_checkLRUP explicitly
  let satHtml = "";
  const satBox = {
    get innerHTML() { return satHtml; },
    set innerHTML(v) { satHtml = String(v); },
    querySelectorAll() { return []; },
    querySelector() { return { value: "", set onclick(_) {}, set oninput(_) {} }; },
  };
  SAT.mount(satBox, uiCtx).selectPreset("php-3-2");
  assert.ok(satHtml.includes("not_satisfiable_of_checkLRUP"));
  assert.ok(satHtml.includes("CNF.checkLRUP"));

  // Shell router handles malformed percent-encoding and __proto__ keys without throwing
  const fs = require("node:fs");
  const vm = require("node:vm");
  const path = require("node:path");
  const shellSrc = fs.readFileSync(path.join(__dirname, "site/playground.js"), "utf8");
  const stubEl = () => ({
    textContent: "", innerHTML: "", dataset: {}, hidden: false,
    setAttribute() {}, addEventListener() {}, appendChild() {}, focus() {},
    querySelectorAll() { return []; },
    querySelector() { return stubEl(); },
  });
  const sandbox = {
    location: { hash: "#%E0%A4%A&__proto__=bad&constructor=bad&lab=matching&preset=worst-case-proposals" },
    history: { replaceState() {} },
    localStorage: { getItem() { return null; }, setItem() {} },
    getComputedStyle() { return { colorScheme: "light" }; },
    document: {
      documentElement: { dataset: {} },
      getElementById(id) { return id === "playground-meta" ? null : stubEl(); },
      querySelectorAll() { return []; },
      createElement() { return stubEl(); },
    },
    PlaygroundSnippets: Snip,
    PlaygroundSQL: SQL,
    PlaygroundReductions: Red,
    PlaygroundSAT: SAT,
    PlaygroundStreaming: CM,
    PlaygroundMatching: GS,
  };
  sandbox.window = { ...sandbox, addEventListener() {} };
  assert.doesNotThrow(() => vm.runInNewContext(shellSrc, sandbox));
  assert.equal(({}).bad, undefined);
});

console.log(`All ${passed} playground engine test suites passed.`);
