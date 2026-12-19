// Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Samuel Schlesinger
//
// CDCL SAT Solver + Independent LRUP/LRAT Certificate Stepper.
// Mirrors CslibFrontier/Algorithms/Lean/CDCL/{System,Exec,Watched}.lean and
// CslibFrontier/Logics/Propositional/CNF/{LRAT,LRATFast,LRATFile}.lean.
"use strict";

(function (root) {
  // ---- Literals, Clauses, and DIMACS (Cslib.Logic.PL.LRAT) -----------------------------------
  // A literal is a nonzero integer in DIMACS representation (`v + 1` positive, `-(v + 1)`
  // negative), matching `(v, true)` and `(v, false)` via Literal.ofDIMACS / Literal.toDIMACS.
  const MAX_DIMACS_VARS = 120;
  const MAX_DIMACS_CLAUSES = 500;
  const MAX_LRAT_STEPS = 5000;
  const MAX_LRAT_TOKENS = 50000;
  const MAX_INT_DIGITS = 30;

  const litVar = (l) => Math.abs(l) - 1;
  const litNeg = (l) => -l;

  function toExactBigInt(x, kind) {
    if (typeof x === "bigint") return x;
    if (typeof x === "number" && Number.isSafeInteger(x)) return BigInt(x);
    throw new RangeError(`Invalid or non-exact ${kind}: ${String(x)} (must be a safe integer or BigInt)`);
  }

  function toPosIdBig(id) {
    const b = toExactBigInt(id, "clause ID");
    if (b <= 0n) throw new RangeError(`Clause ID must be positive, got ${b}`);
    return b;
  }

  function toLitBig(l) {
    const b = toExactBigInt(l, "literal");
    if (b === 0n) throw new RangeError("Literal must be nonzero");
    return b;
  }

  // Exact arbitrary-precision literal index matching Cslib.Logic.PL.CNF.checkLRATFast:
  // `2 * v + b.toNat` (never overflows Number.MAX_SAFE_INTEGER, even above 2^52).
  function litIdx(l) {
    const b = toLitBig(l);
    const v = (b > 0n ? b : -b) - 1n;
    return 2n * v + (b > 0n ? 1n : 0n);
  }

  function fmtLit(l) {
    const b = typeof l === "bigint" ? l : BigInt(l);
    return b > 0n ? `x${b}` : `¬x${-b}`;
  }

  function fmtClause(lits) {
    return lits.length === 0 ? "⊥ (empty)" : `(${lits.map(fmtLit).join(" ∨ ")})`;
  }

  function parseExactIntToken(tok, ctxLabel) {
    if (!/^-?\d+$/.test(tok)) throw new Error(`${ctxLabel}: unexpected token '${tok}'`);
    const digits = tok.startsWith("-") ? tok.slice(1) : tok;
    const trimmed = digits.replace(/^0+/, "") || "0";
    if (trimmed.length > MAX_INT_DIGITS) {
      throw new Error(`${ctxLabel}: integer '${tok.slice(0, 18)}…' exceeds ${MAX_INT_DIGITS}-digit limit`);
    }
    const b = BigInt(tok);
    if (b >= BigInt(Number.MIN_SAFE_INTEGER) && b <= BigInt(Number.MAX_SAFE_INTEGER)) {
      return Number(b);
    }
    return b;
  }

  function parseDIMACS(text) {
    const lines = String(text).split(/\r?\n/);
    const tokens = [];
    let declaredVars = 0;
    for (const raw of lines) {
      const line = raw.trim();
      if (!line || line.startsWith("c") || line.startsWith("%")) continue;
      if (line.startsWith("p")) {
        const m = line.match(/^p\s+cnf\s+(\d+)\s+(\d+)/i);
        if (!m) throw new Error(`Invalid DIMACS header: '${line}'`);
        if (m[1].length > 6 || m[2].length > 6) {
          throw new Error(`Formula exceeds interactive sandbox limit (max ${MAX_DIMACS_VARS} vars, ${MAX_DIMACS_CLAUSES} clauses)`);
        }
        declaredVars = Number(m[1]);
        if (declaredVars > MAX_DIMACS_VARS) {
          throw new Error(`Formula exceeds interactive sandbox limit (max ${MAX_DIMACS_VARS} vars, ${MAX_DIMACS_CLAUSES} clauses)`);
        }
        continue;
      }
      for (const part of line.split(/\s+/)) {
        if (!/^-?\d+$/.test(part)) throw new Error(`Invalid DIMACS token '${part}'`);
        const digits = part.startsWith("-") ? part.slice(1) : part;
        if (digits.replace(/^0+/, "").length > 6) {
          throw new Error(`Literal '${part}' exceeds sandbox limit (max ${MAX_DIMACS_VARS} vars)`);
        }
        tokens.push(Number(part));
        if (tokens.length > 20000) {
          throw new Error(`Formula exceeds interactive sandbox limit (max ${MAX_DIMACS_CLAUSES} clauses)`);
        }
      }
    }
    const clauses = [];
    let cur = [];
    let maxVar = declaredVars;
    for (const n of tokens) {
      if (n === 0) {
        clauses.push(cur);
        cur = [];
      } else {
        if (Math.abs(n) > maxVar) maxVar = Math.abs(n);
        cur.push(n);
      }
    }
    if (cur.length > 0) clauses.push(cur);
    if (clauses.length === 0) throw new Error("DIMACS formula has no clauses");
    if (maxVar > MAX_DIMACS_VARS || clauses.length > MAX_DIMACS_CLAUSES) {
      throw new Error(`Formula exceeds interactive sandbox limit (max ${MAX_DIMACS_VARS} vars, ${MAX_DIMACS_CLAUSES} clauses)`);
    }
    return { numVars: maxVar, clauses };
  }

  function formatDIMACS(numVars, clauses, comment) {
    const out = [];
    if (comment) out.push(`c ${comment}`);
    out.push(`p cnf ${numVars} ${clauses.length}`);
    for (const c of clauses) out.push(`${c.join(" ")} 0`);
    return out.join("\n");
  }

  function verifyModel(clauses, model) {
    // model: 1-indexed boolean map { 1: true, 2: false, ... }
    const clauseResults = clauses.map((c, idx) => {
      const witness = c.find((l) => Boolean(model[Math.abs(l)]) === (l > 0)) || null;
      return { id: idx + 1, clause: c, satisfied: witness !== null, witness };
    });
    return {
      valid: clauseResults.every((r) => r.satisfied),
      satisfiedCount: clauseResults.filter((r) => r.satisfied).length,
      total: clauses.length,
      clauseResults,
    };
  }

  // ---- Complete CDCL Solver with 1-UIP Learning, Clause Deletion & LRAT Log ------------------
  function solveCDCL(cnf, opts = {}) {
    const stepBudget = opts.stepBudget || 50000;
    const enableDeletion = opts.enableDeletion !== false;
    const deleteThreshold = opts.deleteThreshold || 4;
    const { numVars } = cnf;

    // Clause database: Map<id, { id, lits, learned, activity }>
    const db = new Map();
    let nextId = 1;
    for (const raw of cnf.clauses) {
      // Deduplicate identical literals while keeping tautologies recognizable; keep exact input
      // clause under its 1-based ID in the database so LRAT IDs match CNF.lratDB.
      db.set(nextId, { id: nextId, lits: raw.slice(), learned: false, activity: 0 });
      nextId++;
    }
    const numInputClauses = cnf.clauses.length;

    // Variable state: 0-indexed v in [0, numVars)
    const val = new Int8Array(numVars); // 0 unassigned, 1 true, -1 false
    const level = new Int32Array(numVars).fill(-1);
    const reason = new Int32Array(numVars).fill(0); // 0 = decision, >0 = clause ID
    const trailPos = new Int32Array(numVars).fill(-1);
    const phase = new Int8Array(numVars).fill(-1); // phase saving (default false, as in MiniSat)
    const activity = new Float64Array(numVars);
    let varInc = 1.0;

    // Seed initial VSIDS scores with literal occurrence counts.
    for (const c of db.values()) {
      for (const l of c.lits) activity[litVar(l)] += 0.25;
    }

    const trail = []; // [{ lit, level, decision, reason }]
    const levelStart = []; // trail index of decision at level d (1-indexed: levelStart[d-1])
    const decisionLevel = () => levelStart.length;

    const lratActions = []; // { kind: "addRup"|"addEmpty"|"del", id, lits, hints, ids }
    const trace = []; // bounded rich execution log for UI stepping
    const MAX_TRACE = 400;
    const record = (ev) => { if (trace.length < MAX_TRACE) trace.push(ev); };

    const litValue = (l) => {
      const v = val[litVar(l)];
      if (v === 0) return 0;
      return l > 0 ? v : -v;
    };

    function enqueue(l, rsnId, isDec) {
      const v = litVar(l);
      val[v] = l > 0 ? 1 : -1;
      const dl = decisionLevel();
      level[v] = dl;
      reason[v] = isDec ? 0 : rsnId;
      trailPos[v] = trail.length;
      trail.push({ lit: l, level: dl, decision: isDec, reason: isDec ? null : rsnId });
    }

    function backtrackTo(targetLevel) {
      if (decisionLevel() <= targetLevel) return;
      const cut = levelStart[targetLevel];
      for (let i = trail.length - 1; i >= cut; i--) {
        const l = trail[i].lit;
        const v = litVar(l);
        phase[v] = l > 0 ? 1 : -1;
        val[v] = 0;
        level[v] = -1;
        reason[v] = 0;
        trailPos[v] = -1;
      }
      trail.length = cut;
      levelStart.length = targetLevel;
    }

    // Unit propagation across active clauses (deterministic ID order for clear stepping).
    function propagate() {
      let changed = true;
      while (changed) {
        changed = false;
        for (const c of db.values()) {
          let sat = false;
          let undefLit = 0;
          let undefCount = 0;
          for (let i = 0; i < c.lits.length; i++) {
            const l = c.lits[i];
            const lv = litValue(l);
            if (lv === 1) { sat = true; break; }
            if (lv === 0) {
              if (undefCount === 0) { undefLit = l; undefCount = 1; }
              else if (l !== undefLit) { undefCount = 2; break; }
            }
          }
          if (sat) continue;
          if (undefCount === 0) return c; // conflict!
          if (undefCount === 1) {
            enqueue(undefLit, c.id, false);
            record({
              type: "propagate",
              lit: undefLit,
              level: decisionLevel(),
              reasonId: c.id,
              reasonLits: c.lits.slice(),
              trail: trail.map((e) => ({ ...e })),
            });
            changed = true;
            break;
          }
        }
      }
      return null;
    }

    // Collect all level-0 reason clause IDs needed for `rootVars`, sorted oldest-first on trail.
    function collectLevel0Hints(rootVars) {
      const visited = new Set();
      const stack = rootVars.slice();
      const entries = [];
      while (stack.length > 0) {
        const v = stack.pop();
        if (visited.has(v)) continue;
        visited.add(v);
        const rId = reason[v];
        if (rId <= 0) continue;
        entries.push({ pos: trailPos[v], id: rId });
        const rc = db.get(rId);
        for (const l of rc.lits) {
          const u = litVar(l);
          if (u !== v && !visited.has(u)) stack.push(u);
        }
      }
      entries.sort((a, b) => a.pos - b.pos);
      return entries.map((e) => e.id);
    }

    // Root-level conflict refutation (Cslib.Algorithms.Lean.CDCL.refute).
    function buildEmptyCert(conflictClause) {
      const roots = conflictClause.lits.map(litVar);
      const hints = collectLevel0Hints(roots);
      hints.push(conflictClause.id);
      const emptyId = nextId++;
      lratActions.push({ kind: "addEmpty", id: emptyId, hints });
      record({
        type: "unsat",
        conflictId: conflictClause.id,
        conflictLits: conflictClause.lits.slice(),
        emptyId,
        hints,
        trail: trail.map((e) => ({ ...e })),
      });
    }

    // First-UIP conflict analysis (Cslib.Algorithms.Lean.CDCL.analyze in CDCL/Exec.lean).
    function analyzeConflict(conflictClause) {
      const dl = decisionLevel();
      const seen = new Uint8Array(numVars);
      const learnedBelow = [];
      const level0Touched = [];
      const levelDReasons = []; // { pos, id, pivot }
      let pathC = 0;

      function bumpVar(v) {
        activity[v] += varInc;
        if (activity[v] > 1e100) {
          for (let i = 0; i < numVars; i++) activity[i] *= 1e-100;
          varInc *= 1e-100;
        }
      }

      function absorb(clause, skipVar) {
        clause.activity += 1;
        for (const l of clause.lits) {
          const v = litVar(l);
          if (v === skipVar || seen[v]) continue;
          seen[v] = 1;
          bumpVar(v);
          const lv = level[v];
          if (lv === dl) pathC++;
          else if (lv > 0) learnedBelow.push(l);
          else if (lv === 0) level0Touched.push(v);
        }
      }

      absorb(conflictClause, -1);
      let idx = trail.length - 1;
      let uipEntry = null;
      while (true) {
        while (!seen[litVar(trail[idx].lit)]) idx--;
        const e = trail[idx];
        const v = litVar(e.lit);
        idx--;
        pathC--;
        if (pathC === 0) {
          uipEntry = e;
          break;
        }
        const rClause = db.get(e.reason);
        levelDReasons.push({ pos: idx + 1, id: e.reason, pivot: e.lit });
        absorb(rClause, v);
      }
      varInc /= 0.95;

      const uipLit = litNeg(uipEntry.lit);
      // Sort learnedBelow so second-highest decision level comes right after uipLit.
      learnedBelow.sort((a, b) => level[litVar(b)] - level[litVar(a)]);
      const backjumpLevel = learnedBelow.length > 0 ? level[litVar(learnedBelow[0])] : 0;
      const learnedLits = [uipLit, ...learnedBelow];

      // Hints: level-0 antecedents oldest-first, then resolved level-d reasons oldest-first, then K.
      const l0Hints = collectLevel0Hints(level0Touched);
      levelDReasons.sort((a, b) => a.pos - b.pos);
      const hints = [...l0Hints, ...levelDReasons.map((r) => r.id), conflictClause.id];

      return { uipLit, learnedLits, backjumpLevel, hints, resolvedChain: levelDReasons };
    }

    // Certified clause deletion (Cslib.Algorithms.Lean.CDCL.Exec.forget / WExec.maybeReduce).
    function maybeDeleteLearned(lastAddedId) {
      if (!enableDeletion) return;
      const locked = new Set();
      for (const e of trail) if (e.reason) locked.add(e.reason);
      const candidates = [];
      for (const c of db.values()) {
        if (c.learned && c.lits.length >= 2 && !locked.has(c.id) && c.id !== lastAddedId) {
          candidates.push(c);
        }
      }
      if (candidates.length < deleteThreshold) return;
      candidates.sort((a, b) => a.activity - b.activity || a.id - b.id);
      const drop = candidates.slice(0, Math.floor(candidates.length / 2)).map((c) => c.id);
      if (drop.length === 0) return;
      for (const id of drop) db.delete(id);
      lratActions.push({ kind: "del", anchorId: lastAddedId, ids: drop });
      record({ type: "delete", ids: drop, remaining: db.size, trail: trail.map((e) => ({ ...e })) });
    }

    function pickBranchLit() {
      let bestV = -1, bestScore = -1;
      for (let v = 0; v < numVars; v++) {
        if (val[v] === 0 && activity[v] > bestScore) {
          bestScore = activity[v];
          bestV = v;
        }
      }
      if (bestV < 0) return 0;
      return phase[bestV] > 0 ? (bestV + 1) : -(bestV + 1);
    }

    let conflicts = 0, decisions = 0, propagations = 0, deletions = 0;
    let steps = 0;

    while (steps++ < stepBudget) {
      const prevLen = trail.length;
      const conflict = propagate();
      propagations += trail.length - prevLen;

      if (conflict) {
        conflicts++;
        if (decisionLevel() === 0) {
          buildEmptyCert(conflict);
          return {
            status: "UNSAT",
            numVars,
            numInputClauses,
            lratActions,
            lratText: formatLRAT(lratActions),
            trace,
            traceTruncated: trace.length >= MAX_TRACE,
            stats: { decisions, propagations, conflicts, learned: lratActions.filter((a) => a.kind === "addRup").length, deletions },
          };
        }
        const analysis = analyzeConflict(conflict);
        const newId = nextId++;
        record({
          type: "conflict",
          conflictId: conflict.id,
          conflictLits: conflict.lits.slice(),
          level: decisionLevel(),
          learnedId: newId,
          learnedLits: analysis.learnedLits,
          uipLit: analysis.uipLit,
          backjumpLevel: analysis.backjumpLevel,
          hints: analysis.hints,
          resolvedChain: analysis.resolvedChain,
          trail: trail.map((e) => ({ ...e })),
        });
        db.set(newId, { id: newId, lits: analysis.learnedLits, learned: true, activity: 1 });
        lratActions.push({ kind: "addRup", id: newId, lits: analysis.learnedLits, hints: analysis.hints });

        backtrackTo(analysis.backjumpLevel);
        enqueue(analysis.uipLit, newId, false);
        record({
          type: "backjump",
          lit: analysis.uipLit,
          level: decisionLevel(),
          learnedId: newId,
          learnedLits: analysis.learnedLits,
          hints: analysis.hints,
          trail: trail.map((e) => ({ ...e })),
        });
        const beforeDel = db.size;
        maybeDeleteLearned(newId);
        deletions += beforeDel - db.size;
        continue;
      }

      const branch = pickBranchLit();
      if (branch === 0) {
        const model = {};
        for (let v = 0; v < numVars; v++) model[v + 1] = val[v] === 1;
        record({ type: "sat", model, trail: trail.map((e) => ({ ...e })) });
        return {
          status: "SAT",
          numVars,
          numInputClauses,
          model,
          modelCheck: verifyModel(cnf.clauses, model),
          trace,
          traceTruncated: trace.length >= MAX_TRACE,
          stats: { decisions, propagations, conflicts, learned: lratActions.filter((a) => a.kind === "addRup").length, deletions },
        };
      }
      decisions++;
      levelStart.push(trail.length);
      enqueue(branch, 0, true);
      record({
        type: "decide",
        lit: branch,
        level: decisionLevel(),
        trail: trail.map((e) => ({ ...e })),
      });
    }

    throw new Error(`Solver exceeded step budget (${stepBudget})`);
  }

  // ---- LRAT text serialization & parser (Cslib.Logic.PL.CNF.checkDIMACSLRAT) -----------------
  function formatLRAT(actions) {
    let lastId = 0;
    return actions.map((a) => {
      if (a.kind === "addRup") {
        lastId = a.id;
        return `${a.id} ${a.lits.join(" ")} 0 ${a.hints.join(" ")} 0`;
      }
      if (a.kind === "addEmpty") {
        lastId = a.id;
        return `${a.id} 0 ${a.hints.join(" ")} 0`;
      }
      if (a.kind === "del") {
        const anchor = a.anchorId || lastId || 1;
        return `${anchor} d ${a.ids.join(" ")} 0`;
      }
      return "";
    }).join("\n");
  }

  function parseLRAT(text) {
    const lines = String(text).split(/\r?\n/);
    const actions = [];
    let totalTokens = 0;
    const isZero = (v) => v === 0 || v === 0n;
    const isNonPos = (v) => (typeof v === "bigint" ? v <= 0n : v <= 0);
    const isNeg = (v) => (typeof v === "bigint" ? v < 0n : v < 0);

    for (let li = 0; li < lines.length; li++) {
      const line = lines[li].trim();
      if (!line || line.startsWith("c")) continue;
      if (actions.length >= MAX_LRAT_STEPS) {
        throw new Error(`Certificate exceeds interactive limit (${MAX_LRAT_STEPS} steps)`);
      }
      const parts = line.split(/\s+/);
      totalTokens += parts.length;
      if (totalTokens > MAX_LRAT_TOKENS) {
        throw new Error(`Certificate exceeds interactive limit (${MAX_LRAT_TOKENS} tokens)`);
      }
      const lbl = `Line ${li + 1}`;
      // Deletion line: `<anchor> d <id1> <id2> ... 0` or `d <id1> ... 0`
      if (parts[0] === "d" || parts[1] === "d") {
        const start = parts[0] === "d" ? 1 : 2;
        const anchor = parts[0] === "d" ? 0 : parseExactIntToken(parts[0], lbl);
        if (isNeg(anchor)) throw new Error(`${lbl}: invalid deletion prefix '${parts[0]}'`);
        const ids = [];
        let sawZero = false;
        for (let i = start; i < parts.length; i++) {
          if (!/^\d+$/.test(parts[i])) throw new Error(`${lbl}: invalid clause ID '${parts[i]}'`);
          const v = parseExactIntToken(parts[i], lbl);
          if (isZero(v)) { sawZero = true; break; }
          ids.push(v);
        }
        if (!sawZero) throw new Error(`${lbl}: deletion step must end with 0`);
        actions.push({ kind: "del", anchorId: anchor, ids, line: li + 1 });
        continue;
      }
      // Addition line: `<id> <lits...> 0 <hints...> 0`
      const nums = parts.map((p) => parseExactIntToken(p, lbl));
      const id = nums[0];
      if (id === undefined || isNonPos(id)) {
        throw new Error(`${lbl}: step ID must be a positive integer`);
      }
      const firstZero = nums.findIndex((x, i) => i >= 1 && isZero(x));
      if (firstZero < 0) throw new Error(`${lbl}: missing 0 after clause literals`);
      const lits = nums.slice(1, firstZero);
      const secondZero = nums.findIndex((x, i) => i >= firstZero + 1 && isZero(x));
      if (secondZero < 0) throw new Error(`${lbl}: missing 0 after RUP hints`);
      const hints = nums.slice(firstZero + 1, secondZero);
      for (const h of hints) {
        if (isNonPos(h)) {
          throw new Error(`${lbl}: negative hint ${h} (RAT steps are rejected by checkLRUP; supply positive RUP hint IDs)`);
        }
      }
      if (lits.length === 0) actions.push({ kind: "addEmpty", id, hints, line: li + 1 });
      else actions.push({ kind: "addRup", id, lits, hints, line: li + 1 });
    }
    return actions;
  }

  // ---- Independent LRUP Checker (Cslib.Logic.PL.CNF.checkLRUP + LRATFast mark layout) --------
  // Completely decoupled from `solveCDCL`: checks the RUP-only (LRUP) fragment of LRAT (addRup,
  // addEmpty, del; RAT steps rejected) using a Map<bigint, Clause> for exact unbounded clause IDs
  // and a Set<bigint> indexed by `2 * v + b.toNat` (as in LRATFast.lean, so tautological clauses
  // mark both polarities false without float64 precision loss at any variable magnitude).
  function isMarked(asg, key) {
    return asg instanceof Set ? asg.has(key) : Boolean(asg[key]);
  }

  function clauseResidual(clause, asg) {
    // Keep literals whose negation is NOT marked true in `asg` (Cslib.Logic.PL.Clause.residual).
    let hasFirst = false;
    let firstBig = 0n;
    let firstRaw = 0;
    for (let i = 0; i < clause.length; i++) {
      const raw = clause[i];
      const lb = toLitBig(raw);
      if (!isMarked(asg, litIdx(-lb))) {
        if (!hasFirst) {
          hasFirst = true;
          firstBig = lb;
          firstRaw = raw;
        } else if (lb !== firstBig) {
          const rem = clause.filter((m) => !isMarked(asg, litIdx(-toLitBig(m))));
          return { kind: "other", remaining: rem };
        }
      }
    }
    return !hasFirst ? { kind: "empty" } : { kind: "unit", lit: firstRaw };
  }

  function checkLRAT(cnf, actions) {
    // Database keyed by exact BigInt clause ID (avoids JS Array 2^32 index limit and sparse
    // allocation); `everDeleted` tracks prior deletions solely for human-readable diagnostics.
    const db = new Map();
    const everDeleted = new Set();
    cnf.clauses.forEach((c, i) => {
      c.forEach(toLitBig); // validate every input literal is exact and nonzero
      db.set(BigInt(i + 1), c.slice());
    });

    const asg = new Set();
    const mark = (lb, trail) => { const k = litIdx(lb); asg.add(k); trail.push(k); };
    const unmarkAll = (trail) => { for (const k of trail) asg.delete(k); };

    function runPropagate(initialAssumptions, hints) {
      const trail = [];
      for (const l of initialAssumptions) mark(toLitBig(l), trail);
      const hintTrace = [];
      for (let i = 0; i < hints.length; i++) {
        const hRaw = hints[i];
        let hKey;
        try {
          hKey = toPosIdBig(hRaw);
        } catch (e) {
          unmarkAll(trail);
          return { ok: false, reason: e.message, hintTrace };
        }
        const c = db.get(hKey) || null;
        if (!c) {
          unmarkAll(trail);
          return {
            ok: false,
            reason: everDeleted.has(hKey)
              ? `Hint clause #${hKey} was already deleted from the active database`
              : `Hint clause #${hKey} does not exist in the active database`,
            hintTrace,
          };
        }
        const res = clauseResidual(c, asg);
        if (res.kind === "empty") {
          hintTrace.push({ hintId: hRaw, clause: c, outcome: "empty" });
          unmarkAll(trail);
          return { ok: true, hintTrace };
        }
        if (res.kind === "unit") {
          hintTrace.push({ hintId: hRaw, clause: c, outcome: "unit", propagated: res.lit });
          mark(toLitBig(res.lit), trail);
        } else {
          hintTrace.push({ hintId: hRaw, clause: c, outcome: "other", remaining: res.remaining });
          unmarkAll(trail);
          return {
            ok: false,
            reason: `Hint clause #${hKey} ${fmtClause(c)} is NOT unit: multiple non-falsified literals [${res.remaining.map(fmtLit).join(", ")}]`,
            hintTrace,
          };
        }
      }
      unmarkAll(trail);
      return {
        ok: false,
        reason: hints.length === 0
          ? "Empty hint list (propagateHints requires at least one conflict clause hint)"
          : "Hints exhausted without reaching a completely falsified (empty-residual) clause",
        hintTrace,
      };
    }

    const stepReports = [];
    let activeCount = cnf.clauses.length;

    for (let si = 0; si < actions.length; si++) {
      const act = actions[si];
      if (act.kind === "del") {
        const removed = [];
        for (const idRaw of act.ids) {
          const idKey = toPosIdBig(idRaw);
          if (db.has(idKey)) {
            db.delete(idKey);
            everDeleted.add(idKey);
            activeCount--;
            removed.push(idRaw);
          }
        }
        stepReports.push({
          stepIndex: si, kind: "del", ids: act.ids, removed, ok: true, activeCount,
        });
        continue;
      }
      if (act.kind === "addRup") {
        const idKey = toPosIdBig(act.id);
        const assumed = act.lits.map((l) => {
          const b = toLitBig(l);
          return typeof l === "bigint" ? -b : -l;
        });
        const prop = runPropagate(assumed, act.hints);
        if (!prop.ok) {
          stepReports.push({
            stepIndex: si, kind: "addRup", id: act.id, lits: act.lits, assumed,
            hints: act.hints, ok: false, reason: prop.reason, hintTrace: prop.hintTrace, activeCount,
          });
          return {
            accepted: false,
            failedStep: si,
            reason: `Step #${idKey} failed RUP check: ${prop.reason}`,
            stepReports,
          };
        }
        const wasPresent = db.has(idKey);
        db.set(idKey, act.lits.slice());
        everDeleted.delete(idKey);
        if (!wasPresent) activeCount++;
        stepReports.push({
          stepIndex: si, kind: "addRup", id: act.id, lits: act.lits, assumed,
          hints: act.hints, ok: true, hintTrace: prop.hintTrace, activeCount,
        });
        continue;
      }
      if (act.kind === "addEmpty") {
        const idKey = toPosIdBig(act.id);
        const prop = runPropagate([], act.hints);
        stepReports.push({
          stepIndex: si, kind: "addEmpty", id: act.id, assumed: [],
          hints: act.hints, ok: prop.ok, reason: prop.reason || null,
          hintTrace: prop.hintTrace, activeCount,
        });
        if (prop.ok) {
          return {
            accepted: true,
            derivedEmptyId: act.id,
            totalHints: actions.slice(0, si + 1).reduce((s, a) => s + (a.hints ? a.hints.length : 0), 0),
            stepReports,
          };
        }
        return {
          accepted: false,
          failedStep: si,
          reason: `Final empty-clause step #${idKey} rejected: ${prop.reason}`,
          stepReports,
        };
      }
      return { accepted: false, failedStep: si, reason: `Unsupported action kind: ${act.kind}`, stepReports };
    }

    return {
      accepted: false,
      failedStep: actions.length,
      reason: "Certificate ended without deriving the empty clause ⊥",
      stepReports,
    };
  }

  // ---- Formula Generators for Curated Presets ------------------------------------------------
  function genPHP(pigeons, holes) {
    // Variable x(i, j) = i * holes + j + 1: pigeon i sits in hole j.
    const v = (i, j) => i * holes + j + 1;
    const clauses = [];
    for (let i = 0; i < pigeons; i++) {
      const row = [];
      for (let j = 0; j < holes; j++) row.push(v(i, j));
      clauses.push(row);
    }
    for (let j = 0; j < holes; j++) {
      for (let i1 = 0; i1 < pigeons; i1++) {
        for (let i2 = i1 + 1; i2 < pigeons; i2++) {
          clauses.push([-v(i1, j), -v(i2, j)]);
        }
      }
    }
    return formatDIMACS(pigeons * holes, clauses,
      `PHP(${pigeons}, ${holes}): ${pigeons} pigeons into ${holes} holes (UNSAT)`);
  }

  function genThreeColoring(name, n, edges, expected) {
    const v = (u, c) => u * 3 + c + 1;
    const clauses = [];
    for (let u = 0; u < n; u++) {
      clauses.push([v(u, 0), v(u, 1), v(u, 2)]);
      clauses.push([-v(u, 0), -v(u, 1)]);
      clauses.push([-v(u, 0), -v(u, 2)]);
      clauses.push([-v(u, 1), -v(u, 2)]);
    }
    for (const [a, b] of edges) {
      for (let c = 0; c < 3; c++) clauses.push([-v(a, c), -v(b, c)]);
    }
    return formatDIMACS(n * 3, clauses, `3-coloring of ${name} (${expected})`);
  }

  function genPetersen3Col() {
    const edges = [];
    for (let i = 0; i < 5; i++) {
      edges.push([i, (i + 1) % 5]); // outer 5-cycle
      edges.push([i, i + 5]); // spokes
      edges.push([5 + i, 5 + ((i + 2) % 5)]); // inner pentagram
    }
    return genThreeColoring("Petersen graph (10 vertices, 15 edges)", 10, edges, "SAT, χ = 3");
  }

  function genK4ThreeCol() {
    const edges = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]];
    return genThreeColoring("K4 complete graph", 4, edges, "UNSAT, χ = 4 > 3");
  }

  function genTseitinK4() {
    // 4 vertices of K4, 6 edges e1..e6:
    // v0: {1,2,3} charge 1; v1: {1,4,5} charge 0; v2: {2,4,6} charge 0; v3: {3,5,6} charge 0.
    // Sum of charges = 1 (odd), while each edge appears twice (sum = 0 mod 2) => UNSAT!
    const inc = [
      { edges: [1, 2, 3], charge: 1 },
      { edges: [1, 4, 5], charge: 0 },
      { edges: [2, 4, 6], charge: 0 },
      { edges: [3, 5, 6], charge: 0 },
    ];
    const clauses = [];
    for (const { edges: [a, b, c], charge } of inc) {
      // Forbid assignments whose XOR != charge.
      for (let m = 0; m < 8; m++) {
        const ba = (m >> 0) & 1, bb = (m >> 1) & 1, bc = (m >> 2) & 1;
        if ((ba ^ bb ^ bc) !== charge) {
          clauses.push([ba ? -a : a, bb ? -b : b, bc ? -c : c]);
        }
      }
    }
    return formatDIMACS(6, clauses, "Odd-charge Tseitin parity formula on K4 (sum of charges = 1 mod 2, UNSAT)");
  }

  function genLogicPuzzle() {
    // 3 researchers (Ada=0, Bo=1, Cy=2) each pick a distinct specialty (SQL=0, SAT=1, Crypto=2).
    // Clues: Ada does not pick Crypto; if Ada picks SQL then Bo picks Crypto; Cy does not pick SQL;
    // Bo does not pick SQL. Unique solution: Ada=SQL(x1), Bo=Crypto(x6), Cy=SAT(x8)!
    const v = (p, s) => p * 3 + s + 1;
    const clauses = [];
    for (let p = 0; p < 3; p++) {
      clauses.push([v(p, 0), v(p, 1), v(p, 2)]);
      for (let a = 0; a < 3; a++) for (let b = a + 1; b < 3; b++) clauses.push([-v(p, a), -v(p, b)]);
    }
    for (let s = 0; s < 3; s++) {
      for (let p1 = 0; p1 < 3; p1++) for (let p2 = p1 + 1; p2 < 3; p2++) clauses.push([-v(p1, s), -v(p2, s)]);
    }
    clauses.push([-v(0, 2)]); // Ada != Crypto
    clauses.push([-v(0, 0), v(1, 2)]); // Ada=SQL -> Bo=Crypto
    clauses.push([-v(2, 0)]); // Cy != SQL
    clauses.push([-v(1, 0), -v(2, 1)]); // not (Bo=SQL and Cy=SAT)
    clauses.push([v(0, 0), v(2, 2)]); // Ada=SQL or Cy=Crypto
    return formatDIMACS(9, clauses,
      "3x3 logic puzzle (Ada/Bo/Cy x SQL/SAT/Crypto): satisfiable with decisions, conflict & 1-UIP backjump");
  }

  const PRESETS = [
    {
      id: "php-3-2",
      label: "Pigeonhole PHP(3, 2) · UNSAT",
      dimacs: genPHP(3, 2),
      blurb: "3 pigeons cannot fit into 2 holes (6 vars, 9 clauses). Step through CDCL's 1-UIP learned clauses, then watch the independent LRAT checker verify every RUP hint chain — or tamper with a hint to watch verification fail!",
    },
    {
      id: "k4-3col",
      label: "K₄ 3-coloring · UNSAT",
      dimacs: genK4ThreeCol(),
      blurb: "K₄ has chromatic number 4, so its 3-coloring CNF (12 vars, 34 clauses) is unsatisfiable. CDCL refutes color permutations by learning asserting clauses and emits a verified LRAT proof.",
    },
    {
      id: "petersen-3col",
      label: "Petersen 3-coloring · SAT",
      dimacs: genPetersen3Col(),
      blurb: "The Petersen graph (10 vertices, 15 edges; 30 vars, 85 clauses) is 3-colorable. CDCL finds a complete model, and the independent model checker exhibits a true literal in all 85 clauses.",
    },
    {
      id: "tseitin-k4",
      label: "Tseitin parity on K₄ · UNSAT",
      dimacs: genTseitinK4(),
      blurb: "Six edge variables on K₄ constrained to odd degree at v₀ and even degree at v₁, v₂, v₃ (16 3-CNF clauses). Summing mod 2 yields 0 = 1 — CDCL derives ⊥ with explicit RUP certificates.",
    },
    {
      id: "php-4-3",
      label: "Pigeonhole PHP(4, 3) · UNSAT + deletions",
      dimacs: genPHP(4, 3),
      blurb: "4 pigeons into 3 holes (12 vars, 22 clauses): triggers clause-database reduction (d ... 0 deletion steps in LRAT) alongside RUP additions while still verifying cleanly in milliseconds.",
    },
    {
      id: "logic-puzzle",
      label: "3×3 Assignment Puzzle · SAT",
      dimacs: genLogicPuzzle(),
      blurb: "Assign Ada, Bo, and Cy to SQL, SAT, and Crypto under logical clues (9 vars, 26 clauses). Step through unit propagation and verify the unique satisfying assignment.",
    },
  ];

  // ---- Tamper helpers for interactive certificate breaking -----------------------------------
  function tamperDropHint(lratText) {
    const lines = lratText.split("\n").filter((l) => l.trim());
    for (let i = 0; i < lines.length; i++) {
      const parts = lines[i].trim().split(/\s+/);
      if (parts[1] === "d") continue;
      const z1 = parts.indexOf("0", 1);
      const z2 = parts.indexOf("0", z1 + 1);
      if (z2 - z1 > 2) {
        parts.splice(z1 + 1, 1); // drop the first RUP propagation hint!
        lines[i] = parts.join(" ");
        return lines.join("\n");
      }
    }
    // Fallback: drop the only hint from line 0.
    if (lines.length > 0) {
      const parts = lines[0].trim().split(/\s+/);
      const z1 = parts.indexOf("0", 1);
      if (z1 >= 0 && parts[z1 + 1] !== "0") parts.splice(z1 + 1, 1);
      lines[0] = parts.join(" ");
    }
    return lines.join("\n");
  }

  function tamperStrengthenClause(lratText) {
    const lines = lratText.split("\n").filter((l) => l.trim());
    for (let i = 0; i < lines.length; i++) {
      const parts = lines[i].trim().split(/\s+/);
      if (parts[1] === "d") continue;
      const z1 = parts.indexOf("0", 1);
      if (z1 > 2) {
        // Drop a literal from the learned clause (claiming a stronger, non-implied clause!).
        parts.splice(z1 - 1, 1);
        lines[i] = parts.join(" ");
        return lines.join("\n");
      } else if (z1 === 2) {
        parts[1] = parts[1].startsWith("-") ? parts[1].slice(1) : `-${parts[1]}`; // flip polarity!
        lines[i] = parts.join(" ");
        return lines.join("\n");
      }
    }
    return lratText;
  }

  function tamperPrematureDelete(lratText) {
    const lines = lratText.split("\n").filter((l) => l.trim());
    // Delete original clause #1 right at the beginning of the proof.
    lines.unshift("1 d 1 0");
    return lines.join("\n");
  }

  // ---- Interactive DOM view ------------------------------------------------------------------
  function mount(container, ctx) {
    const { esc, apiLink, copyText, leanWebUrl, snippets, setPresetHash } = ctx;
    let state = {
      presetId: PRESETS[0].id,
      dimacs: PRESETS[0].dimacs,
      blurb: PRESETS[0].blurb,
      cnf: null,
      solveRes: null,
      error: null,
      traceIdx: 0,
      lratText: "",
      lratStepIdx: 0,
      lratAutoJump: false,
    };
    let lastLratSteps = 0;
    let lratTimer = null;

    function runSolver(dimacs, blurb, presetId) {
      state.dimacs = dimacs;
      if (blurb !== undefined) state.blurb = blurb;
      if (presetId !== undefined) state.presetId = presetId;
      try {
        const cnf = parseDIMACS(dimacs);
        const res = solveCDCL(cnf, { deleteThreshold: 4 });
        state.cnf = cnf;
        state.solveRes = res;
        state.error = null;
        // Start trace view on first conflict (or final event) so user sees rich content right away.
        const firstConf = res.trace.findIndex((e) => e.type === "conflict");
        state.traceIdx = firstConf >= 0 ? firstConf : Math.max(0, res.trace.length - 1);
        state.lratText = res.status === "UNSAT" ? res.lratText : "";
        state.lratStepIdx = 0;
        state.lratAutoJump = false;
      } catch (e) {
        state.error = e.message;
        state.solveRes = null;
      }
    }

    runSolver(PRESETS[0].dimacs, PRESETS[0].blurb, PRESETS[0].id);

    function renderTrailStep(ev) {
      if (!ev) return `<p class="empty">No trace steps recorded.</p>`;
      const trailPills = ev.trail.map((e) => {
        const cls = e.decision ? "pill-dec" : "pill-prop";
        const tag = e.decision ? `@L${e.level} dec` : `@L${e.level} #${e.reason}`;
        return `<span class="pill ${cls} mono">${esc(fmtLit(e.lit))} <span class="muted">${esc(tag)}</span></span>`;
      }).join(" ");

      let headline = "";
      if (ev.type === "decide") {
        headline = `<span class="badge badge-info">Decide @ L${ev.level}</span> Branch on <code>${esc(fmtLit(ev.lit))}</code> (<code>BasicStep.decide</code>)`;
      } else if (ev.type === "propagate") {
        headline = `<span class="badge badge-good">UnitPropagate @ L${ev.level}</span> Clause <code>#${ev.reasonId} ${esc(fmtClause(ev.reasonLits))}</code> forces <code>${esc(fmtLit(ev.lit))}</code>`;
      } else if (ev.type === "conflict") {
        const nodes = [
          { lbl: `1-UIP ${fmtLit(-ev.uipLit)}`, sub: `asserts ${fmtLit(ev.uipLit)}`, col: "var(--s7)" },
          ...ev.resolvedChain.slice(0, 5).map((r) => ({ lbl: fmtLit(r.pivot), sub: `reason #${r.id}`, col: "var(--s1)" })),
          { lbl: "⊥ conflict", sub: `clause #${ev.conflictId}`, col: "var(--critical)" },
        ];
        const boxW = 94, gap = 22, svgW = nodes.length * boxW + (nodes.length - 1) * gap + 12;
        let flowSvg = `<div class="table-scroll" style="margin:8px 0 4px"><svg viewBox="0 0 ${svgW} 48" style="width:${svgW}px;height:48px;display:block" role="img" aria-label="1-UIP conflict implication chain">`;
        nodes.forEach((nd, i) => {
          const x = 6 + i * (boxW + gap);
          flowSvg += `<rect x="${x}" y="4" width="${boxW}" height="38" rx="6" fill="var(--raised)" stroke="${nd.col}" stroke-width="1.6"/>` +
            `<text x="${x + boxW / 2}" y="20" text-anchor="middle" font-size="11" font-weight="650" fill="var(--ink)">${esc(nd.lbl)}</text>` +
            `<text x="${x + boxW / 2}" y="34" text-anchor="middle" font-size="9.5" fill="var(--muted)">${esc(nd.sub)}</text>`;
          if (i + 1 < nodes.length) {
            const ax = x + boxW + 2, bx = x + boxW + gap - 3;
            flowSvg += `<line x1="${ax}" y1="23" x2="${bx}" y2="23" stroke="var(--axis)" stroke-width="1.5"/>` +
              `<polygon points="${bx},19 ${bx + 4},23 ${bx},27" fill="var(--axis)"/>`;
          }
        });
        flowSvg += `</svg></div>`;
        headline = `<span class="badge badge-bad">Conflict @ L${ev.level} → 1-UIP Learn #${ev.learnedId}</span>
          Falsified <code>#${ev.conflictId} ${esc(fmtClause(ev.conflictLits))}</code>.<br>
          <span class="small">Learned asserting clause <code>#${ev.learnedId}: ${esc(fmtClause(ev.learnedLits))}</code> ·
          Backjump target: <code>L${ev.backjumpLevel}</code> ·
          Emitted LRAT RUP hints (oldest→conflict): <code>[${ev.hints.join(", ")}]</code></span>${flowSvg}`;
      } else if (ev.type === "backjump") {
        headline = `<span class="badge badge-warn">Backjump → L${ev.level}</span> Undo trail above L${ev.level} and assert <code>${esc(fmtLit(ev.lit))}</code> by learned clause <code>#${ev.learnedId}</code> (<code>Exec.afterConflict</code>)`;
      } else if (ev.type === "delete") {
        headline = `<span class="badge">Forget (${ev.ids.length} clauses)</span> Certified deletion of inactive learned IDs <code>[${ev.ids.join(", ")}]</code> (${ev.remaining} clauses remain, <code>Exec.forget</code>)`;
      } else if (ev.type === "unsat") {
        headline = `<span class="badge badge-bad">Fail @ L0 → UNSAT</span> Conflict on <code>#${ev.conflictId} ${esc(fmtClause(ev.conflictLits))}</code> with no decisions left; emits empty clause <code>#${ev.emptyId}: ⊥</code> with RUP hints <code>[${ev.hints.join(", ")}]</code> (<code>Refutation.cert</code>)`;
      } else if (ev.type === "sat") {
        headline = `<span class="badge badge-good">Final state → SAT</span> Every clause satisfied, no unassigned variables left (<code>CDCL.final_of_reachable</code>)`;
      }
      return `<div class="step-detail">
        <div class="small" style="margin-bottom:8px">${headline}</div>
        <div class="section-title" style="margin-top:6px">Trail M (${ev.trail.length} assigned literals, oldest → newest)</div>
        <div class="chips trail-box">${trailPills || `<span class="muted small">Empty trail []</span>`}</div>
      </div>`;
    }

    function renderLRATPanel() {
      const res = state.solveRes;
      if (res.status === "SAT") {
        const mc = res.modelCheck;
        const modelStr = Object.entries(res.model)
          .map(([v, b]) => `${b ? "" : "¬"}x${v}`).join(", ");
        const sampleRows = mc.clauseResults.slice(0, 14).map((r) =>
          `<tr><td class="mono num">#${r.id}</td><td class="mono small">${esc(fmtClause(r.clause))}</td>` +
          `<td class="mono">${r.witness ? `<span class="badge badge-good">✓ ${esc(fmtLit(r.witness))} = true</span>` : `<span class="badge badge-bad">✕ false</span>`}</td></tr>`
        ).join("");
        return `<div class="card" style="margin-top:16px">
          <div class="card-head">
            <h3>Independent Model Checker: <span class="badge badge-good">✓ ${mc.satisfiedCount}/${mc.total} clauses satisfied</span></h3>
            <span class="small">${apiLink("CslibFrontier/Algorithms/Lean/CDCL/System", "Cslib.Algorithms.Lean.CDCL.final_of_reachable", "CDCL.final_of_reachable")}</span>
          </div>
          <div class="code-box mono small" style="margin:8px 0">σ = { ${esc(modelStr)} }</div>
          <div class="table-scroll"><table class="compact">
            <thead><tr><th>Clause</th><th>Literals</th><th>Satisfying literal</th></tr></thead>
            <tbody>${sampleRows}</tbody>
          </table></div>
          ${mc.total > 14 ? `<p class="small muted">All ${mc.total} clauses verified; showing first 14 above.</p>` : ""}
        </div>`;
      }

      // UNSAT: independent LRAT certificate editor + stepper
      let lratErr = null, check = null;
      try {
        const actions = parseLRAT(state.lratText);
        check = checkLRAT(state.cnf, actions);
      } catch (e) {
        lratErr = e.message;
      }

      let verdictHtml = "";
      let stepInspectorHtml = "";
      lastLratSteps = check ? check.stepReports.length : 0;
      if (lratErr) {
        state.lratAutoJump = false;
        verdictHtml = `<div class="callout callout-bad small"><b>LRAT parse error:</b> ${esc(lratErr)}</div>`;
      } else if (!check.accepted) {
        if (state.lratAutoJump) {
          state.lratStepIdx = Math.min(check.failedStep, Math.max(0, check.stepReports.length - 1));
          state.lratAutoJump = false;
        }
        verdictHtml = `<div class="callout callout-bad small"><b>✗ REJECTED by checkLRUP mirror:</b> ${esc(check.reason)}</div>`;
      } else {
        state.lratAutoJump = false;
        verdictHtml = `<div class="callout callout-good small">
          <b>✓ VERIFIED UNSAT by independent LRUP checker!</b> Derived empty clause <code>#${esc(check.derivedEmptyId)}: ⊥</code>
          across <b>${check.stepReports.length}</b> proof step(s) and <b>${check.totalHints}</b> checked unit-propagation hints
          (${apiLink("CslibFrontier/Logics/Propositional/CNF/LRAT", "Cslib.Logic.PL.CNF.not_satisfiable_of_checkLRUP", "not_satisfiable_of_checkLRUP")}).
          The solver itself need not be trusted.</div>`;
      }

      if (check && check.stepReports.length > 0) {
        const idx = Math.max(0, Math.min(check.stepReports.length - 1, state.lratStepIdx));
        state.lratStepIdx = idx;
        const sr = check.stepReports[idx];
        let srBody = "";
        if (sr.kind === "del") {
          srBody = `<p class="small"><b>Deletion step:</b> removes IDs <code>[${sr.ids.join(", ")}]</code> from array DB (<code>db[id] := none</code>). Active clauses remaining: <b>${sr.activeCount}</b>.</p>`;
        } else {
          const title = sr.kind === "addEmpty"
            ? `Derive empty clause <code>#${sr.id}: ⊥</code> (start with empty assumption trail <code>[]</code>)`
            : `Verify RUP clause <code>#${sr.id}: ${esc(fmtClause(sr.lits))}</code> — assume negation <code>[${sr.assumed.map(fmtLit).join(", ")}]</code>`;
          const hRows = sr.hintTrace.map((ht, hi) => {
            const outCell = ht.outcome === "empty"
              ? `<span class="badge badge-good">⊥ Residual.empty (conflict reached!)</span>`
              : ht.outcome === "unit"
                ? `<span class="badge badge-info">Residual.unit → mark ${esc(fmtLit(ht.propagated))}</span>`
                : `<span class="badge badge-bad">✗ Residual.other [${ht.remaining.map(fmtLit).join(", ")}]</span>`;
            return `<tr><td class="num small">${hi + 1}</td><td class="mono num">#${ht.hintId}</td>` +
              `<td class="mono small">${esc(fmtClause(ht.clause))}</td><td>${outCell}</td></tr>`;
          }).join("");
          srBody = `<p class="small">${title} ${sr.ok ? `<span class="badge badge-good">✓ step OK</span>` : `<span class="badge badge-bad">✗ FAILED</span>`}</p>
            ${sr.reason ? `<p class="small" style="color:var(--critical)"><b>Failure reason:</b> ${esc(sr.reason)}</p>` : ""}
            <div class="table-scroll"><table class="compact">
              <thead><tr><th>#</th><th>Hint ID</th><th>Looked-up clause</th><th><code>Clause.residual</code> transition</th></tr></thead>
              <tbody>${hRows || `<tr><td colspan="4" class="empty">No hints checked before failure</td></tr>`}</tbody>
            </table></div>`;
        }
        stepInspectorHtml = `<div class="subcard card" style="margin-top:10px">
          <div class="controls" style="margin-bottom:6px">
            <strong>LRAT Stepper (${idx + 1} / ${check.stepReports.length})</strong>
            <button class="chip" type="button" id="lrat-prev" ${idx === 0 ? "disabled" : ""}>← Prev</button>
            <button class="chip" type="button" id="lrat-next" ${idx >= check.stepReports.length - 1 ? "disabled" : ""}>Next →</button>
            <button class="chip" type="button" id="lrat-last">Jump to ⊥</button>
          </div>
          ${srBody}
        </div>`;
      }

      return `<div class="card" style="margin-top:16px">
        <div class="card-head">
          <h3>Independent LRAT Proof Certificate &amp; Tamper Test</h3>
          <span class="small">${apiLink("CslibFrontier/Logics/Propositional/CNF/LRAT", "Cslib.Logic.PL.CNF.checkLRUP", "checkLRUP")} · ${apiLink("CslibFrontier/Logics/Propositional/CNF/LRATFast", "Cslib.Logic.PL.CNF.checkLRATFast", "checkLRATFast")} · ${apiLink("CslibFrontier/Logics/Propositional/CNF/LRATFile", "Cslib.Logic.PL.CNF.checkDIMACSLRAT", "checkDIMACSLRAT")}</span>
        </div>
        <p class="small muted">RUP-only LRAT (<code>CNF.checkLRUP</code>, using <code>checkLRATFast</code>'s <code>2v + b</code> literal marks; full RAT steps live in <code>checkLRATFast</code>): <code>&lt;id&gt; &lt;lits…&gt; 0 &lt;hint_ids…&gt; 0</code> (input clauses <code>1..${res.numInputClauses}</code>; <code>&lt;id&gt; d &lt;ids…&gt; 0</code> deletes). Edit or tamper to test soundness:</p>
        <div class="btn-row" style="margin-bottom:8px">
          <button class="chip" type="button" id="lrat-tamper-hint">Tamper: drop a RUP hint</button>
          <button class="chip" type="button" id="lrat-tamper-lit">Tamper: strengthen learned clause</button>
          <button class="chip" type="button" id="lrat-tamper-del">Tamper: delete clause #1 early</button>
          <button class="chip" type="button" id="lrat-restore">Restore valid certificate</button>
        </div>
        <textarea id="lrat-input" class="code-input mono" rows="6" spellcheck="false">${esc(state.lratText)}</textarea>
        <div style="margin-top:10px">${verdictHtml}</div>
        ${stepInspectorHtml}
      </div>`;
    }

    function render() {
      if (lratTimer !== null) { clearTimeout(lratTimer); lratTimer = null; }
      const presetBtns = PRESETS.map((p) =>
        `<button class="chip" type="button" data-preset="${esc(p.id)}" aria-pressed="${p.id === state.presetId}">${esc(p.label)}</button>`
      ).join("");

      let mainHtml = "";
      if (state.error) {
        mainHtml = `<div class="callout callout-bad" style="margin-top:12px"><b>Error:</b> ${esc(state.error)}</div>`;
      } else if (state.solveRes) {
        const res = state.solveRes;
        const st = res.stats;
        const tIdx = Math.max(0, Math.min(res.trace.length - 1, state.traceIdx));
        const ev = res.trace[tIdx];
        mainHtml = `
          <div class="tiles" style="margin:12px 0">
            <div class="card tile"><span class="label">CDCL Verdict</span>
              <span class="value" style="color:${res.status === "SAT" ? "var(--good)" : "var(--s2)"}">${res.status}</span>
              <span class="note">${res.numVars} vars · ${res.numInputClauses} input clauses</span></div>
            <div class="card tile"><span class="label">Decisions / Propagations</span>
              <span class="value num">${st.decisions} / ${st.propagations}</span>
              <span class="note">VSIDS + phase saving</span></div>
            <div class="card tile"><span class="label">Conflicts / 1-UIP Learned</span>
              <span class="value num">${st.conflicts} / ${st.learned}</span>
              <span class="note">${st.deletions} clause deletion(s)</span></div>
            <div class="card tile"><span class="label">Certificate</span>
              <span class="value num">${res.status === "UNSAT" ? `${res.lratActions.length} steps` : "Model ✓"}</span>
              <span class="note">${res.status === "UNSAT" ? "LRUP/LRAT RUP hints" : `${res.numInputClauses}/${res.numInputClauses} clauses true`}</span></div>
          </div>

          <div class="card">
            <div class="card-head">
              <h3>CDCL Execution Replay (<span id="sat-step-count">${tIdx + 1} / ${res.trace.length}${res.traceTruncated ? "+" : ""}</span>)</h3>
              <span class="small">${apiLink("CslibFrontier/Algorithms/Lean/CDCL/Exec/Analysis", "Cslib.Algorithms.Lean.CDCL.analyze", "CDCL.analyze")} · ${apiLink("CslibFrontier/Algorithms/Lean/CDCL/Watched", "Cslib.Algorithms.Lean.CDCL.solve", "CDCL.solve")}</span>
            </div>
            <div class="controls" style="margin-top:8px">
              <button class="chip" type="button" id="sat-first" ${tIdx === 0 ? "disabled" : ""}>⏮ Start</button>
              <button class="chip" type="button" id="sat-prev" ${tIdx === 0 ? "disabled" : ""}>← Step</button>
              <input id="sat-slider" type="range" min="0" max="${Math.max(0, res.trace.length - 1)}" value="${tIdx}" style="flex:1;min-width:140px" aria-label="CDCL step">
              <button class="chip" type="button" id="sat-next" ${tIdx >= res.trace.length - 1 ? "disabled" : ""}>Step →</button>
              <button class="chip" type="button" id="sat-next-conf">Next conflict ⚡</button>
              <button class="chip" type="button" id="sat-end" ${tIdx >= res.trace.length - 1 ? "disabled" : ""}>End ⏭</button>
            </div>
            <div id="sat-step-body">${renderTrailStep(ev)}</div>
          </div>

          ${renderLRATPanel()}
        `;
      }

      container.innerHTML = `
        <div class="lab-intro">
          <div>
            <h2>CDCL SAT Solver &amp; Verified LRAT Certificate Stepper</h2>
            <p class="sub">Run Conflict-Driven Clause Learning with 1-UIP conflict analysis and non-chronological
              backjumping, then verify UNSAT refutations step-by-step with an independent RUP-only LRAT checker mirroring <code>CNF.checkLRUP</code> (with <code>checkLRATFast</code>'s literal-mark layout).</p>
          </div>
          <div class="links">
            ${apiLink("CslibFrontier/Algorithms/Lean/CDCL/System", "Cslib.Algorithms.Lean.CDCL.BasicStep", "CDCL.System")}
            ${apiLink("CslibFrontier/Algorithms/Lean/CDCL/Watched", "Cslib.Algorithms.Lean.CDCL.solve", "CDCL.solve")}
            ${apiLink("CslibFrontier/Logics/Propositional/CNF/LRATFast", "Cslib.Logic.PL.CNF.checkLRATFast", "checkLRATFast")}
          </div>
        </div>

        <div class="controls"><span class="small muted">Presets:</span><div class="chips">${presetBtns}</div></div>
        <p class="callout small">${esc(state.blurb)}</p>

        <div class="card">
          <div class="card-head">
            <label for="sat-dimacs"><strong>DIMACS CNF Input</strong> <span class="muted small">(clauses numbered <code>1..m</code>; each clause ends with <code>0</code>)</span></label>
            <div class="btn-row">
              <button class="chip" type="button" id="sat-solve-btn"><b>▶ Run CDCL</b></button>
              <button class="chip" type="button" id="sat-copy-lean">Copy Lean LRUP snippet</button>
              <a class="chip" href="${esc(leanWebUrl(snippets.sat))}" target="_blank" rel="noopener">Open excerpt in Lean 4 Web ↗</a>
            </div>
          </div>
          <textarea id="sat-dimacs" class="code-input mono" rows="5" spellcheck="false">${esc(state.dimacs)}</textarea>
        </div>

        ${mainHtml}
      `;

      container.querySelectorAll("[data-preset]").forEach((b) => {
        b.onclick = () => {
          const p = PRESETS.find((x) => x.id === b.dataset.preset) || PRESETS[0];
          runSolver(p.dimacs, p.blurb, p.id);
          setPresetHash("sat", p.id);
          render();
        };
      });
      const dimacsArea = container.querySelector("#sat-dimacs");
      if (dimacsArea) dimacsArea.oninput = () => { state.dimacs = dimacsArea.value; };
      container.querySelector("#sat-solve-btn").onclick = () => {
        runSolver(dimacsArea.value, state.blurb, state.presetId);
        render();
      };
      container.querySelector("#sat-copy-lean").onclick = (ev) => {
        copyText(ev.currentTarget, snippets.sat, "Copied Lean snippet!");
      };

      const bind = (sel, fn) => { const el = container.querySelector(sel); if (el) el.onclick = fn; };
      bind("#sat-first", () => { state.traceIdx = 0; render(); });
      bind("#sat-prev", () => { state.traceIdx = Math.max(0, state.traceIdx - 1); render(); });
      bind("#sat-next", () => { state.traceIdx = Math.min(state.solveRes.trace.length - 1, state.traceIdx + 1); render(); });
      bind("#sat-end", () => { state.traceIdx = state.solveRes.trace.length - 1; render(); });
      bind("#sat-next-conf", () => {
        const tr = state.solveRes.trace;
        let j = tr.findIndex((e, i) => i > state.traceIdx && (e.type === "conflict" || e.type === "unsat" || e.type === "sat"));
        if (j < 0) j = tr.findIndex((e) => e.type === "conflict" || e.type === "unsat");
        if (j >= 0) { state.traceIdx = j; render(); }
      });
      const slider = container.querySelector("#sat-slider");
      if (slider) {
        slider.oninput = () => {
          const res = state.solveRes;
          if (!res) return;
          const idx = Math.max(0, Math.min(res.trace.length - 1, Number(slider.value)));
          state.traceIdx = idx;
          const cnt = container.querySelector("#sat-step-count");
          if (cnt) cnt.textContent = `${idx + 1} / ${res.trace.length}${res.traceTruncated ? "+" : ""}`;
          const body = container.querySelector("#sat-step-body");
          if (body) body.innerHTML = renderTrailStep(res.trace[idx]);
          const setDis = (sel, d) => { const el = container.querySelector(sel); if (el) el.disabled = d; };
          setDis("#sat-first", idx === 0);
          setDis("#sat-prev", idx === 0);
          setDis("#sat-next", idx >= res.trace.length - 1);
          setDis("#sat-end", idx >= res.trace.length - 1);
        };
      }

      const lratInp = container.querySelector("#lrat-input");
      if (lratInp) {
        lratInp.oninput = () => {
          state.lratText = lratInp.value;
          state.lratAutoJump = true;
          if (lratTimer !== null) clearTimeout(lratTimer);
          lratTimer = setTimeout(() => {
            lratTimer = null;
            const s = lratInp.selectionStart, e = lratInp.selectionEnd;
            render();
            const nx = container.querySelector("#lrat-input");
            if (nx && !container.hidden) { nx.focus(); nx.setSelectionRange(s, e); }
          }, 220);
        };
      }
      bind("#lrat-tamper-hint", () => { state.lratText = tamperDropHint(state.solveRes.lratText); state.lratAutoJump = true; render(); });
      bind("#lrat-tamper-lit", () => { state.lratText = tamperStrengthenClause(state.solveRes.lratText); state.lratAutoJump = true; render(); });
      bind("#lrat-tamper-del", () => { state.lratText = tamperPrematureDelete(state.solveRes.lratText); state.lratAutoJump = true; render(); });
      bind("#lrat-restore", () => { state.lratText = state.solveRes.lratText; state.lratStepIdx = 0; state.lratAutoJump = false; render(); });
      bind("#lrat-prev", () => { state.lratStepIdx = Math.max(0, state.lratStepIdx - 1); render(); });
      bind("#lrat-next", () => { state.lratStepIdx = Math.min(Math.max(0, lastLratSteps - 1), state.lratStepIdx + 1); render(); });
      bind("#lrat-last", () => { state.lratStepIdx = Math.max(0, lastLratSteps - 1); render(); });
    }

    return {
      render,
      selectPreset(id) {
        if (id && PRESETS.some((p) => p.id === id)) {
          const p = PRESETS.find((x) => x.id === id);
          runSolver(p.dimacs, p.blurb, p.id);
        }
        render();
      },
      presets: PRESETS,
    };
  }

  const exported = {
    litVar, litNeg, litIdx, fmtLit, fmtClause,
    parseDIMACS, formatDIMACS, verifyModel,
    solveCDCL, formatLRAT, parseLRAT, clauseResidual, checkLRAT,
    tamperDropHint, tamperStrengthenClause, tamperPrematureDelete,
    genPHP, genK4ThreeCol, genPetersen3Col, genTseitinK4, genLogicPuzzle,
    PRESETS, mount,
  };

  if (typeof module !== "undefined" && module.exports) module.exports = exported;
  root.PlaygroundSAT = exported;
})(typeof globalThis !== "undefined" ? globalThis : this);
