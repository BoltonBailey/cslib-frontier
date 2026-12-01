// Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Samuel Schlesinger
//
// 3-Valued Bag SQL & Verified Rewrite Lab.
// Browser-side JS mirror of CslibFrontier/Languages/SQL/{Truth,Value,Scalar,Expr,Typing,Query,
// QueryEquiv,QueryLaws,Simplify,JoinSize}.lean. Differential-tested by test_engines.cjs.
"use strict";

(function (root) {
  // ---- Three-valued Kleene logic (Cslib.SQL.Truth) -------------------------------------------
  const TRUTH_VALUES = ["false", "unknown", "true"];
  const truthRank = (t) => (t === "false" ? 0 : t === "unknown" ? 1 : 2);
  const truthOfRank = (r) => TRUTH_VALUES[r];
  const truthAnd = (a, b) => truthOfRank(Math.min(truthRank(a), truthRank(b)));
  const truthOr = (a, b) => truthOfRank(Math.max(truthRank(a), truthRank(b)));
  const truthNot = (a) => (a === "false" ? "true" : a === "true" ? "false" : "unknown");
  const truthOfBool = (b) => (b ? "true" : "false");
  const truthIsTrue = (t) => t === "true";

  // ---- Values and Datums (Cslib.SQL.Value) ---------------------------------------------------
  // Datum: null (SQL NULL = Lean `none`) | { tag: "int", val: BigInt }
  //      | { tag: "text", val: string } | { tag: "bool", val: boolean }.
  const vInt = (z) => ({ tag: "int", val: typeof z === "bigint" ? z : BigInt(z) });
  const vText = (s) => ({ tag: "text", val: String(s) });
  const vBool = (b) => ({ tag: "bool", val: Boolean(b) });
  const truthToDatum = (t) => (t === "unknown" ? null : vBool(t === "true"));

  const ok = (val) => ({ ok: true, val });
  const err = (code) => ({ ok: false, err: code }); // "typeMismatch" | "divisionByZero"

  function hasType(d, tau) {
    return d === null || d.tag === tau;
  }

  function datumEq(a, b) {
    if (a === null && b === null) return true;
    if (a === null || b === null) return false;
    return a.tag === b.tag && a.val === b.val;
  }

  function rowEq(r1, r2) {
    if (r1.length !== r2.length) return false;
    for (let i = 0; i < r1.length; i++) if (!datumEq(r1[i], r2[i])) return false;
    return true;
  }

  function rowKey(r) {
    return JSON.stringify(r.map((d) =>
      d === null ? ["N"] : d.tag === "int" ? ["I", d.val.toString()] : [d.tag[0].toUpperCase(), d.val]));
  }

  function formatDatum(d) {
    if (d === null) return "NULL";
    if (d.tag === "int") return d.val.toString();
    if (d.tag === "text") return "'" + d.val.replace(/'/g, "''") + "'";
    return d.val ? "TRUE" : "FALSE";
  }

  function formatDatumLean(d) {
    if (d === null) return "none";
    if (d.tag === "int") {
      const s = d.val.toString();
      return d.val < 0n ? `some (.int (${s}))` : `some (.int ${s})`;
    }
    if (d.tag === "text") return `some (.text ${JSON.stringify(d.val)})`;
    return `some (.bool ${d.val ? "true" : "false"})`;
  }

  function datumToTruth(d) {
    if (d === null) return ok("unknown");
    if (d.tag === "bool") return ok(truthOfBool(d.val));
    return err("typeMismatch");
  }

  function datumAsInt(d) {
    if (d === null) return ok(null);
    if (d.tag === "int") return ok(d.val);
    return err("typeMismatch");
  }

  function datumAsText(d) {
    if (d === null) return ok(null);
    if (d.tag === "text") return ok(d.val);
    return err("typeMismatch");
  }

  // ---- Scalar operations (Cslib.SQL.Scalar) --------------------------------------------------
  function compareCodePoints(s, t) {
    const a = Array.from(s), b = Array.from(t);
    const n = Math.min(a.length, b.length);
    for (let i = 0; i < n; i++) {
      const ca = a[i].codePointAt(0), cb = b[i].codePointAt(0);
      if (ca !== cb) return ca < cb ? -1 : 1;
    }
    return a.length === b.length ? 0 : a.length < b.length ? -1 : 1;
  }

  function valueCmp(a, b) {
    if (a.tag !== b.tag) return err("typeMismatch");
    if (a.tag === "int") return ok(a.val < b.val ? -1 : a.val > b.val ? 1 : 0);
    if (a.tag === "text") return ok(compareCodePoints(a.val, b.val));
    return ok(a.val === b.val ? 0 : !a.val ? -1 : 1);
  }

  const CMP_NEGATE = { eq: "ne", ne: "eq", lt: "ge", le: "gt", gt: "le", ge: "lt" };
  const CMP_SWAP = { eq: "eq", ne: "ne", lt: "gt", le: "ge", gt: "lt", ge: "le" };
  const CMP_SQL = { eq: "=", ne: "<>", lt: "<", le: "<=", gt: ">", ge: ">=" };
  const ARITH_SQL = { add: "+", sub: "-", mul: "*", div: "/", mod: "%" };

  function cmpTest(op, ord) {
    switch (op) {
      case "eq": return ord === 0;
      case "ne": return ord !== 0;
      case "lt": return ord < 0;
      case "le": return ord <= 0;
      case "gt": return ord > 0;
      case "ge": return ord >= 0;
      default: throw new Error("unknown cmp op: " + op);
    }
  }

  function evalCmp(op, a, b) {
    if (a === null || b === null) return ok("unknown");
    const c = valueCmp(a, b);
    return c.ok ? ok(truthOfBool(cmpTest(op, c.val))) : c;
  }

  // JS BigInt `/` truncates toward zero and `%` keeps dividend sign, matching Lean Int.tdiv/tmod.
  function evalArith(op, x, y) {
    switch (op) {
      case "add": return ok(x + y);
      case "sub": return ok(x - y);
      case "mul": return ok(x * y);
      case "div": return y === 0n ? err("divisionByZero") : ok(x / y);
      case "mod": return y === 0n ? err("divisionByZero") : ok(x % y);
      default: throw new Error("unknown arith op: " + op);
    }
  }

  function evalUnOp(op, d) {
    switch (op) {
      case "not": {
        const t = datumToTruth(d);
        return t.ok ? ok(truthToDatum(truthNot(t.val))) : t;
      }
      case "neg": {
        const x = datumAsInt(d);
        if (!x.ok) return x;
        return ok(x.val === null ? null : vInt(-x.val));
      }
      case "isNull": return ok(vBool(d === null));
      case "isNotNull": return ok(vBool(d !== null));
      default: throw new Error("unknown unOp: " + op);
    }
  }

  // Strict left-to-right operand checking before NULL propagation (Cslib.SQL.evalBinOp).
  function evalBinOp(op, a, b) {
    if (op.kind === "arith") {
      const x = datumAsInt(a);
      if (!x.ok) return x;
      const y = datumAsInt(b);
      if (!y.ok) return y;
      if (x.val === null || y.val === null) return ok(null);
      const z = evalArith(op.op, x.val, y.val);
      return z.ok ? ok(vInt(z.val)) : z;
    }
    if (op.kind === "cmp") {
      const t = evalCmp(op.op, a, b);
      return t.ok ? ok(truthToDatum(t.val)) : t;
    }
    if (op.kind === "and" || op.kind === "or") {
      const s = datumToTruth(a);
      if (!s.ok) return s;
      const t = datumToTruth(b);
      if (!t.ok) return t;
      return ok(truthToDatum(op.kind === "and" ? truthAnd(s.val, t.val) : truthOr(s.val, t.val)));
    }
    if (op.kind === "concat") {
      const x = datumAsText(a);
      if (!x.ok) return x;
      const y = datumAsText(b);
      if (!y.ok) return y;
      if (x.val === null || y.val === null) return ok(null);
      return ok(vText(x.val + y.val));
    }
    throw new Error("unknown binOp: " + JSON.stringify(op));
  }

  // Cslib.SQL.Datum.inList: strict left-to-right Kleene disjunction of `e = v_i`, from FALSE.
  function datumInList(e, vs) {
    let acc = "false";
    for (let i = 0; i < vs.length; i++) {
      const t = evalCmp("eq", e, vs[i]);
      if (!t.ok) return t;
      // Recurse through remaining elements strictly even if `acc` is already `true`.
      acc = truthOr(acc, t.val);
    }
    return ok(acc);
  }

  // ---- Expressions (Cslib.SQL.Expr & Cslib.SQL.Typing) ---------------------------------------
  const E = {
    lit: (v) => ({ kind: "lit", v }),
    null: (tau = "int") => ({ kind: "null", tau }),
    col: (i) => ({ kind: "col", i }),
    unary: (op, e) => ({ kind: "unary", op, e }),
    binary: (op, e1, e2) => ({ kind: "binary", op, e1, e2 }),
    arith: (op, e1, e2) => ({ kind: "binary", op: { kind: "arith", op }, e1, e2 }),
    cmp: (op, e1, e2) => ({ kind: "binary", op: { kind: "cmp", op }, e1, e2 }),
    and: (e1, e2) => ({ kind: "binary", op: { kind: "and" }, e1, e2 }),
    or: (e1, e2) => ({ kind: "binary", op: { kind: "or" }, e1, e2 }),
    concat: (e1, e2) => ({ kind: "binary", op: { kind: "concat" }, e1, e2 }),
    inList: (e, vs) => ({ kind: "inList", e, vs }),
    caseWhen: (c, a, b) => ({ kind: "caseWhen", c, a, b }),
  };

  function evalExpr(row, e) {
    switch (e.kind) {
      case "lit": return ok(e.v);
      case "null": return ok(null);
      case "col": return ok(row[e.i]);
      case "unary": {
        const d = evalExpr(row, e.e);
        return d.ok ? evalUnOp(e.op, d.val) : d;
      }
      case "binary": {
        const d1 = evalExpr(row, e.e1);
        if (!d1.ok) return d1;
        const d2 = evalExpr(row, e.e2);
        if (!d2.ok) return d2;
        return evalBinOp(e.op, d1.val, d2.val);
      }
      case "inList": {
        const d = evalExpr(row, e.e);
        if (!d.ok) return d;
        const t = datumInList(d.val, e.vs);
        return t.ok ? ok(truthToDatum(t.val)) : t;
      }
      case "caseWhen": {
        const dc = evalExpr(row, e.c);
        if (!dc.ok) return dc;
        const tc = datumToTruth(dc.val);
        if (!tc.ok) return tc;
        return truthIsTrue(tc.val) ? evalExpr(row, e.a) : evalExpr(row, e.b);
      }
      default: throw new Error("unknown expr: " + e.kind);
    }
  }

  function evalTruth(row, e) {
    const d = evalExpr(row, e);
    return d.ok ? datumToTruth(d.val) : d;
  }

  // Produce a concise human-readable trace explaining why a predicate yielded true/false/unknown.
  function tracePredicate(row, e, colNames) {
    const steps = [];
    function go(node) {
      const res = evalExpr(row, node);
      if (node.kind === "binary" && (node.op.kind === "and" || node.op.kind === "or")) {
        go(node.e1);
        go(node.e2);
      } else if (node.kind === "unary" && node.op === "not") {
        go(node.e);
      }
      if (node.kind === "binary" && node.op.kind === "cmp") {
        const r1 = evalExpr(row, node.e1), r2 = evalExpr(row, node.e2);
        const t = res.ok ? datumToTruth(res.val) : res;
        steps.push({
          expr: formatExpr(node, colNames),
          detail: r1.ok && r2.ok ? `${formatDatum(r1.val)} ${CMP_SQL[node.op.op]} ${formatDatum(r2.val)}` : "error",
          outcome: t.ok ? t.val.toUpperCase() : "ERROR:" + t.err,
        });
      } else if (node.kind === "inList") {
        const r1 = evalExpr(row, node.e);
        const t = res.ok ? datumToTruth(res.val) : res;
        steps.push({
          expr: formatExpr(node, colNames),
          detail: r1.ok ? `${formatDatum(r1.val)} IN (${node.vs.map(formatDatum).join(", ")})` : "error",
          outcome: t.ok ? t.val.toUpperCase() : "ERROR:" + t.err,
        });
      } else if (node.kind === "unary" && (node.op === "isNull" || node.op === "isNotNull")) {
        const r1 = evalExpr(row, node.e);
        const t = res.ok ? datumToTruth(res.val) : res;
        steps.push({
          expr: formatExpr(node, colNames),
          detail: r1.ok ? `${formatDatum(r1.val)} ${node.op === "isNull" ? "IS NULL" : "IS NOT NULL"}` : "error",
          outcome: t.ok ? t.val.toUpperCase() : "ERROR:" + t.err,
        });
      }
      return res;
    }
    go(e);
    const top = evalTruth(row, e);
    return {
      verdict: top.ok ? top.val : "error",
      error: top.ok ? null : top.err,
      kept: top.ok && truthIsTrue(top.val),
      atoms: steps,
    };
  }

  // Typing & safety (Cslib.SQL.Typing)
  function unOpTypeOf(op, tau) {
    if (op === "not") return tau === "bool" ? "bool" : null;
    if (op === "neg") return tau === "int" ? "int" : null;
    if (op === "isNull" || op === "isNotNull") return "bool";
    return null;
  }

  function binOpTypeOf(op, t1, t2) {
    if (op.kind === "arith") return t1 === "int" && t2 === "int" ? "int" : null;
    if (op.kind === "cmp") return t1 === t2 ? "bool" : null;
    if (op.kind === "and" || op.kind === "or") return t1 === "bool" && t2 === "bool" ? "bool" : null;
    if (op.kind === "concat") return t1 === "text" && t2 === "text" ? "text" : null;
    return null;
  }

  function exprTypeOf(ctx, e) {
    switch (e.kind) {
      case "lit": return e.v.tag;
      case "null": return e.tau;
      case "col": return e.i >= 0 && e.i < ctx.length ? ctx[e.i] : null;
      case "unary": {
        const t = exprTypeOf(ctx, e.e);
        return t ? unOpTypeOf(e.op, t) : null;
      }
      case "binary": {
        const t1 = exprTypeOf(ctx, e.e1), t2 = exprTypeOf(ctx, e.e2);
        return t1 && t2 ? binOpTypeOf(e.op, t1, t2) : null;
      }
      case "inList": {
        const t = exprTypeOf(ctx, e.e);
        if (!t) return null;
        return e.vs.every((v) => hasType(v, t)) ? "bool" : null;
      }
      case "caseWhen": {
        const ta = exprTypeOf(ctx, e.a), tc = exprTypeOf(ctx, e.c), tb = exprTypeOf(ctx, e.b);
        return ta && tc === "bool" && tb === ta ? ta : null;
      }
      default: return null;
    }
  }

  const isDivisionOp = (op) => op.kind === "arith" && (op.op === "div" || op.op === "mod");
  const isNonzeroIntLit = (e) => e.kind === "lit" && e.v.tag === "int" && e.v.val !== 0n;

  function exprDivSafe(e) {
    switch (e.kind) {
      case "lit": case "null": case "col": return true;
      case "unary": return exprDivSafe(e.e);
      case "binary":
        return (!isDivisionOp(e.op) || isNonzeroIntLit(e.e2)) &&
          exprDivSafe(e.e1) && exprDivSafe(e.e2);
      case "inList": return exprDivSafe(e.e);
      case "caseWhen": return exprDivSafe(e.c) && exprDivSafe(e.a) && exprDivSafe(e.b);
      default: return false;
    }
  }

  const exprIsSafe = (ctx, e) => exprTypeOf(ctx, e) !== null && exprDivSafe(e);
  const exprIsSafePredicate = (ctx, e) => exprTypeOf(ctx, e) === "bool" && exprDivSafe(e);

  // Substitution and lowering across join scopes (Cslib.SQL.Expr)
  function exprSubst(sigma, e) {
    switch (e.kind) {
      case "lit": case "null": return e;
      case "col": return sigma[e.i];
      case "unary": return E.unary(e.op, exprSubst(sigma, e.e));
      case "binary": return E.binary(e.op, exprSubst(sigma, e.e1), exprSubst(sigma, e.e2));
      case "inList": return E.inList(exprSubst(sigma, e.e), e.vs);
      case "caseWhen": return E.caseWhen(exprSubst(sigma, e.c), exprSubst(sigma, e.a), exprSubst(sigma, e.b));
      default: return e;
    }
  }

  function exprLower(fn, e) {
    switch (e.kind) {
      case "lit": case "null": return e;
      case "col": {
        const j = fn(e.i);
        return j === null ? null : E.col(j);
      }
      case "unary": {
        const x = exprLower(fn, e.e);
        return x ? E.unary(e.op, x) : null;
      }
      case "binary": {
        const x1 = exprLower(fn, e.e1), x2 = exprLower(fn, e.e2);
        return x1 && x2 ? E.binary(e.op, x1, x2) : null;
      }
      case "inList": {
        const x = exprLower(fn, e.e);
        return x ? E.inList(x, e.vs) : null;
      }
      case "caseWhen": {
        const xc = exprLower(fn, e.c), xa = exprLower(fn, e.a), xb = exprLower(fn, e.b);
        return xc && xa && xb ? E.caseWhen(xc, xa, xb) : null;
      }
      default: return null;
    }
  }

  const exprLowerLeft = (n, e) => exprLower((i) => (i < n ? i : null), e);
  const exprLowerRight = (n, e) => exprLower((i) => (i >= n ? i - n : null), e);

  function asLiteral(e) {
    if (e.kind === "lit") return { isLit: true, datum: e.v };
    if (e.kind === "null") return { isLit: true, datum: null };
    return { isLit: false, datum: null };
  }

  const ofDatum = (tau, d) => (d === null ? E.null(tau) : E.lit(d));

  // ---- Proof-producing expression simplifier (Cslib.SQL.Expr.simplify) -----------------------
  function simpUnary(ctx, op, e) {
    const lit = asLiteral(e);
    if (lit.isLit) {
      const r = evalUnOp(op, lit.datum);
      if (r.ok) return ofDatum(exprTypeOf(ctx, E.unary(op, e)) || "bool", r.val);
    }
    if (op === "not") {
      if (e.kind === "binary" && e.op.kind === "cmp") {
        return E.cmp(CMP_NEGATE[e.op.op], e.e1, e.e2);
      }
      if (e.kind === "unary" && e.op === "not") {
        return exprTypeOf(ctx, e.e) === "bool" ? e.e : E.unary("not", e);
      }
      if (e.kind === "unary" && e.op === "isNull") return E.unary("isNotNull", e.e);
      if (e.kind === "unary" && e.op === "isNotNull") return E.unary("isNull", e.e);
    }
    if (op === "neg" && e.kind === "unary" && e.op === "neg") {
      return exprTypeOf(ctx, e.e) === "int" ? e.e : E.unary("neg", e);
    }
    return E.unary(op, e);
  }

  const isBoolLit = (e, b) => e.kind === "lit" && e.v.tag === "bool" && e.v.val === b;
  const isIntLit = (e, z) => e.kind === "lit" && e.v.tag === "int" && e.v.val === z;

  function simpBinary(ctx, op, e1, e2) {
    const l1 = asLiteral(e1), l2 = asLiteral(e2);
    if (l1.isLit && l2.isLit) {
      const r = evalBinOp(op, l1.datum, l2.datum);
      if (r.ok) return ofDatum(exprTypeOf(ctx, E.binary(op, e1, e2)) || "bool", r.val);
    }
    if (op.kind === "and") {
      if (isBoolLit(e2, true) && exprTypeOf(ctx, e1) === "bool") return e1;
      if (isBoolLit(e1, true) && exprTypeOf(ctx, e2) === "bool") return e2;
      if (isBoolLit(e2, false) && exprIsSafePredicate(ctx, e1)) return E.lit(vBool(false));
      if (isBoolLit(e1, false) && exprIsSafePredicate(ctx, e2)) return E.lit(vBool(false));
    } else if (op.kind === "or") {
      if (isBoolLit(e2, false) && exprTypeOf(ctx, e1) === "bool") return e1;
      if (isBoolLit(e1, false) && exprTypeOf(ctx, e2) === "bool") return e2;
      if (isBoolLit(e2, true) && exprIsSafePredicate(ctx, e1)) return E.lit(vBool(true));
      if (isBoolLit(e1, true) && exprIsSafePredicate(ctx, e2)) return E.lit(vBool(true));
    } else if (op.kind === "arith" && op.op === "add") {
      if (isIntLit(e2, 0n) && exprTypeOf(ctx, e1) === "int") return e1;
      if (isIntLit(e1, 0n) && exprTypeOf(ctx, e2) === "int") return e2;
    } else if (op.kind === "arith" && op.op === "sub") {
      if (isIntLit(e2, 0n) && exprTypeOf(ctx, e1) === "int") return e1;
    } else if (op.kind === "arith" && op.op === "mul") {
      if (isIntLit(e2, 1n) && exprTypeOf(ctx, e1) === "int") return e1;
      if (isIntLit(e1, 1n) && exprTypeOf(ctx, e2) === "int") return e2;
      // Note: x * 0 is intentionally NOT rewritten because NULL * 0 = NULL!
    }
    return E.binary(op, e1, e2);
  }

  function simpInList(ctx, e, vs) {
    const lit = asLiteral(e);
    if (lit.isLit) {
      const r = datumInList(lit.datum, vs);
      if (r.ok) return ofDatum("bool", truthToDatum(r.val));
    }
    if (vs.length === 0) return exprIsSafe(ctx, e) ? E.lit(vBool(false)) : E.inList(e, []);
    if (vs.length === 1) return E.cmp("eq", e, ofDatum(exprTypeOf(ctx, e) || "bool", vs[0]));
    return E.inList(e, vs);
  }

  function simpCaseWhen(c, a, b) {
    if (isBoolLit(c, true)) return a;
    if (isBoolLit(c, false) || c.kind === "null") return b;
    return E.caseWhen(c, a, b);
  }

  function simplifyExpr(ctx, e) {
    switch (e.kind) {
      case "lit": case "null": case "col": return e;
      case "unary": return simpUnary(ctx, e.op, simplifyExpr(ctx, e.e));
      case "binary": return simpBinary(ctx, e.op, simplifyExpr(ctx, e.e1), simplifyExpr(ctx, e.e2));
      case "inList": return simpInList(ctx, simplifyExpr(ctx, e.e), e.vs);
      case "caseWhen":
        return simpCaseWhen(simplifyExpr(ctx, e.c), simplifyExpr(ctx, e.a), simplifyExpr(ctx, e.b));
      default: return e;
    }
  }

  // ---- Queries (Cslib.SQL.Query, QueryEquiv, QueryLaws, Simplify, JoinSize) ------------------
  const Q = {
    table: (name) => ({ kind: "table", name }),
    select: (p, q) => ({ kind: "select", p, q }),
    project: (es, q, aliases = null) => ({ kind: "project", es, q, aliases }),
    join: (theta, q1, q2) => ({ kind: "join", theta, q1, q2 }),
    unionAll: (q1, q2) => ({ kind: "unionAll", q1, q2 }),
    distinct: (q) => ({ kind: "distinct", q }),
  };

  function queryArity(schema, q) {
    switch (q.kind) {
      case "table": return schema[q.name].length;
      case "select": case "distinct": return queryArity(schema, q.q);
      case "project": return q.es.length;
      case "join": return queryArity(schema, q.q1) + queryArity(schema, q.q2);
      case "unionAll": return queryArity(schema, q.q1);
      default: return 0;
    }
  }

  const MAX_SANDBOX_ROWS = 5000;
  const MAX_RENDER_ROWS = 100;
  const MAX_TRACE_ROWS = 16;

  function queryColMeta(schema, q) {
    switch (q.kind) {
      case "table":
        return schema[q.name].map((c) => ({
          table: q.name, name: c.name, ident: c.name, type: c.type,
        }));
      case "select": case "distinct": return queryColMeta(schema, q.q);
      case "project": {
        const inner = queryColMeta(schema, q.q);
        const innerNames = formatColNames(inner);
        const ctx = queryTypeOf(schema, q.q);
        return q.es.map((e, idx) => {
          const alias = q.aliases && q.aliases[idx];
          const fromCol = !alias && e.kind === "col" && inner[e.i] ? inner[e.i] : null;
          const ident = alias || (fromCol ? fromCol.ident : null);
          const nm = alias || (fromCol ? fromCol.name : formatExpr(e, innerNames));
          const tbl = fromCol ? fromCol.table : null;
          return { table: tbl, name: nm, ident, type: ctx ? exprTypeOf(ctx, e) : null };
        });
      }
      case "join": return queryColMeta(schema, q.q1).concat(queryColMeta(schema, q.q2));
      case "unionAll": return queryColMeta(schema, q.q1);
      default: return [];
    }
  }

  function formatColNames(meta) {
    const counts = Object.create(null);
    meta.forEach((c) => { counts[c.name] = (counts[c.name] || 0) + 1; });
    const multiTable = meta.some((m) => m.table !== (meta[0] && meta[0].table));
    return meta.map((c, idx) => {
      if (c.table && (counts[c.name] > 1 || multiTable)) {
        return `${c.table}.${c.name}`;
      }
      return c.name || `#${idx}`;
    });
  }

  function queryTypeOf(schema, q) {
    switch (q.kind) {
      case "table": return schema[q.name] ? schema[q.name].map((c) => c.type) : null;
      case "select": {
        const g = queryTypeOf(schema, q.q);
        return g && exprTypeOf(g, q.p) === "bool" ? g : null;
      }
      case "project": {
        const g = queryTypeOf(schema, q.q);
        if (!g) return null;
        const out = [];
        for (let i = 0; i < q.es.length; i++) {
          const t = exprTypeOf(g, q.es[i]);
          if (!t) return null;
          out.push(t);
        }
        return out;
      }
      case "join": {
        const g = queryTypeOf(schema, q.q1), d = queryTypeOf(schema, q.q2);
        if (!g || !d) return null;
        const gd = g.concat(d);
        return exprTypeOf(gd, q.theta) === "bool" ? gd : null;
      }
      case "unionAll": {
        const g = queryTypeOf(schema, q.q1), d = queryTypeOf(schema, q.q2);
        if (!g || !d || g.length !== d.length) return null;
        return g.every((t, i) => t === d[i]) ? g : null;
      }
      case "distinct": return queryTypeOf(schema, q.q);
      default: return null;
    }
  }

  function dbConforms(schema, db) {
    for (const [tName, cols] of Object.entries(schema)) {
      const rows = db[tName] || [];
      for (const r of rows) {
        if (r.length !== cols.length) return false;
        for (let i = 0; i < cols.length; i++) if (!hasType(r[i], cols[i].type)) return false;
      }
    }
    return true;
  }

  // Mathlib List.dedup keeps the LAST occurrence of each duplicate element, treating NULL = NULL.
  function listDedup(rows) {
    const out = [];
    for (let i = 0; i < rows.length; i++) {
      let appearsLater = false;
      for (let j = i + 1; j < rows.length; j++) {
        if (rowEq(rows[i], rows[j])) { appearsLater = true; break; }
      }
      if (!appearsLater) out.push(rows[i]);
    }
    return out;
  }

  function rowProduct(rs, ss) {
    const out = [];
    for (const r of rs) for (const s of ss) out.push(r.concat(s));
    return out;
  }

  function evalRow(es, r) {
    const out = [];
    for (let i = 0; i < es.length; i++) {
      const d = evalExpr(r, es[i]);
      if (!d.ok) return d;
      out.push(d.val);
    }
    return ok(out);
  }

  function filterRows(p, rs) {
    const out = [];
    for (const r of rs) {
      const t = evalTruth(r, p);
      if (!t.ok) return t;
      if (truthIsTrue(t.val)) out.push(r);
    }
    return ok(out);
  }

  const sandboxLimitErr = (count, limit) => ({
    ok: false, sandboxLimit: true, err: "sandboxLimit", count, limit,
  });

  function evalQuery(schema, db, q, opts) {
    const maxRows = opts && opts.maxRows !== undefined ? opts.maxRows : MAX_SANDBOX_ROWS;
    switch (q.kind) {
      case "table": {
        const src = db[q.name] || [];
        if (src.length > maxRows) return sandboxLimitErr(src.length, maxRows);
        return ok(src.map((r) => r.slice()));
      }
      case "select": {
        const rs = evalQuery(schema, db, q.q, opts);
        return rs.ok ? filterRows(q.p, rs.val) : rs;
      }
      case "project": {
        const rs = evalQuery(schema, db, q.q, opts);
        if (!rs.ok) return rs;
        const out = [];
        for (const r of rs.val) {
          const pr = evalRow(q.es, r);
          if (!pr.ok) return pr;
          out.push(pr.val);
        }
        return ok(out);
      }
      case "join": {
        const rs = evalQuery(schema, db, q.q1, opts);
        if (!rs.ok) return rs;
        const ss = evalQuery(schema, db, q.q2, opts);
        if (!ss.ok) return ss;
        const pairCount = rs.val.length * ss.val.length;
        if (pairCount > maxRows) return sandboxLimitErr(pairCount, maxRows);
        return filterRows(q.theta, rowProduct(rs.val, ss.val));
      }
      case "unionAll": {
        const rs = evalQuery(schema, db, q.q1, opts);
        if (!rs.ok) return rs;
        const ss = evalQuery(schema, db, q.q2, opts);
        if (!ss.ok) return ss;
        const total = rs.val.length + ss.val.length;
        if (total > maxRows) return sandboxLimitErr(total, maxRows);
        return ok(rs.val.concat(ss.val));
      }
      case "distinct": {
        const rs = evalQuery(schema, db, q.q, opts);
        return rs.ok ? ok(listDedup(rs.val)) : rs;
      }
      default: throw new Error("unknown query: " + q.kind);
    }
  }

  // Evaluate with Kleene row-by-row predicate trace on the outermost WHERE or JOIN ON.
  function evalQueryWithTrace(schema, db, q, opts) {
    const maxRows = opts && opts.maxRows !== undefined ? opts.maxRows : MAX_SANDBOX_ROWS;
    const result = evalQuery(schema, db, q, opts);
    let traceNode = q;
    while (traceNode.kind === "project" || traceNode.kind === "distinct") traceNode = traceNode.q;
    let rowTraces = null;
    let traceTotal = 0;
    let traceLabel = null;
    if (!result.sandboxLimit && traceNode.kind === "select") {
      const inner = evalQuery(schema, db, traceNode.q, opts);
      const colNames = formatColNames(queryColMeta(schema, traceNode.q));
      traceLabel = `WHERE ${formatExpr(traceNode.p, colNames)}`;
      if (inner.ok) {
        traceTotal = inner.val.length;
        rowTraces = inner.val.slice(0, MAX_TRACE_ROWS).map((r) => ({
          row: r, colNames, ...tracePredicate(r, traceNode.p, colNames),
        }));
      }
    } else if (!result.sandboxLimit && traceNode.kind === "join") {
      const rs = evalQuery(schema, db, traceNode.q1, opts);
      const ss = evalQuery(schema, db, traceNode.q2, opts);
      const colNames = formatJoinColNames(schema, traceNode);
      traceLabel = `ON ${formatExpr(traceNode.theta, colNames)}`;
      if (rs.ok && ss.ok && rs.val.length * ss.val.length <= maxRows) {
        traceTotal = rs.val.length * ss.val.length;
        rowTraces = [];
        for (let i = 0; i < rs.val.length && rowTraces.length < MAX_TRACE_ROWS; i++) {
          for (let j = 0; j < ss.val.length && rowTraces.length < MAX_TRACE_ROWS; j++) {
            const r = rs.val[i].concat(ss.val[j]);
            rowTraces.push({ row: r, colNames, ...tracePredicate(r, traceNode.theta, colNames) });
          }
        }
      }
    }
    const joinInfo = result.sandboxLimit ? null : inspectEquijoin(schema, db, q, opts);
    return { result, rowTraces, traceTotal, traceLabel, joinInfo, colMeta: queryColMeta(schema, q) };
  }

  // Cslib.SQL.Query.{length_eq_joinSize_filterMap_of_eval_join_eqCols_eq_ok,
  // eval_join_eqCols_length_eq_joinSize_filterMap_of_typeOf,
  // eval_join_table_eqCols_length_eq_joinSize_filterMap}
  function inspectEquijoin(schema, db, q, opts) {
    let node = q;
    let hasOuterFilterOrDistinct = false;
    while (node.kind === "project" || node.kind === "select" || node.kind === "distinct") {
      if (node.kind === "select" || node.kind === "distinct") hasOuterFilterOrDistinct = true;
      node = node.q;
    }
    if (node.kind !== "join") return null;
    const th = node.theta;
    if (!(th.kind === "binary" && th.op.kind === "cmp" && th.op.op === "eq" &&
      th.e1.kind === "col" && th.e2.kind === "col")) return null;
    const n1 = queryArity(schema, node.q1);
    let leftIdx = null, rightIdx = null;
    if (th.e1.i < n1 && th.e2.i >= n1) { leftIdx = th.e1.i; rightIdx = th.e2.i - n1; }
    else if (th.e2.i < n1 && th.e1.i >= n1) { leftIdx = th.e2.i; rightIdx = th.e1.i - n1; }
    else return null;

    // The join node itself must succeed (e.g. rejects emp.dept = dept.title typeMismatch!).
    const r1 = evalQuery(schema, db, node.q1, opts);
    const r2 = evalQuery(schema, db, node.q2, opts);
    const rJoin = evalQuery(schema, db, node, opts);
    if (!r1.ok || !r2.ok || !rJoin.ok) return null;

    const t1 = queryTypeOf(schema, node.q1);
    const t2 = queryTypeOf(schema, node.q2);
    const sameKeyType = Boolean(t1 && t2 && t1[leftIdx] === t2[rightIdx]);
    const bothTables = node.q1.kind === "table" && node.q2.kind === "table";

    const jCols = formatJoinColNames(schema, node);
    const buckets = new Map();
    let leftNulls = 0, rightNulls = 0;
    const keyOf = (d) => `${d.tag}:${d.tag === "int" ? d.val.toString() : JSON.stringify(d.val)}`;
    for (const r of r1.val) {
      const d = r[leftIdx];
      if (d === null) { leftNulls++; continue; }
      const k = keyOf(d);
      if (!buckets.has(k)) buckets.set(k, { datum: d, cL: 0, cR: 0 });
      buckets.get(k).cL++;
    }
    for (const s of r2.val) {
      const d = s[rightIdx];
      if (d === null) { rightNulls++; continue; }
      const k = keyOf(d);
      if (!buckets.has(k)) buckets.set(k, { datum: d, cL: 0, cR: 0 });
      buckets.get(k).cR++;
    }
    const entries = Array.from(buckets.values()).map((b) => ({
      label: formatDatum(b.datum), cL: b.cL, cR: b.cR, prod: b.cL * b.cR,
    }));
    const joinSizeNonNull = entries.reduce((acc, e) => acc + e.prod, 0);
    const joinSizeWithNull = joinSizeNonNull + leftNulls * rightNulls;
    return {
      leftCol: jCols[leftIdx], rightCol: jCols[n1 + rightIdx],
      leftLen: r1.val.length, rightLen: r2.val.length,
      entries, leftNulls, rightNulls,
      joinSizeNonNull, joinSizeWithNull,
      nullWouldInflate: leftNulls > 0 && rightNulls > 0,
      sameKeyType,
      bothTables,
      hasOuterFilterOrDistinct,
    };
  }

  // ---- Equivalence relation (Cslib.SQL.Query.Equiv) ------------------------------------------
  function bagCounts(rows) {
    const m = new Map();
    for (const r of rows) {
      const k = rowKey(r);
      m.set(k, (m.get(k) || 0) + 1);
    }
    return m;
  }

  function relAt(level, r1, r2) {
    if ((r1 && r1.sandboxLimit) || (r2 && r2.sandboxLimit)) {
      throw new Error("Cannot compare queries when an evaluation hit the sandbox row cap");
    }
    // Query.Equiv compares Except.toOption: both fail, or both succeed and satisfy ℓ.Rel.
    if (!r1.ok && !r2.ok) return true;
    if (r1.ok !== r2.ok) return false;
    const a = r1.val, b = r2.val;
    if (level === "ordered") {
      return a.length === b.length && a.every((row, i) => rowEq(row, b[i]));
    }
    const ca = bagCounts(a), cb = bagCounts(b);
    if (ca.size !== cb.size) return false;
    for (const [k, v] of ca.entries()) {
      if (!cb.has(k)) return false;
      if (level === "bag" && cb.get(k) !== v) return false;
    }
    return true;
  }

  // ---- Proof-producing query simplifier (Cslib.SQL.Query.simplify) ---------------------------
  function simpSelect(schema, p, q) {
    const g = queryTypeOf(schema, q);
    if (!g) return Q.select(p, q);
    const sp = simplifyExpr(g, p);
    return isBoolLit(sp, true) ? q : Q.select(sp, q);
  }

  function simpProject(schema, es, q, aliases) {
    const g = queryTypeOf(schema, q);
    if (!g) return Q.project(es, q, aliases);
    const es2 = es.map((e) => simplifyExpr(g, e));
    if (es2.length === g.length && es2.every((e, i) => e.kind === "col" && e.i === i)) return q;
    return Q.project(es2, q, aliases);
  }

  function simpJoin(schema, theta, q1, q2) {
    const g = queryTypeOf(schema, q1), d = queryTypeOf(schema, q2);
    return g && d ? Q.join(simplifyExpr(g.concat(d), theta), q1, q2) : Q.join(theta, q1, q2);
  }

  function pushSelect(schema, p, q) {
    if (q.kind === "table") return simpSelect(schema, p, q);
    if (q.kind === "select") {
      const g = queryTypeOf(schema, q.q);
      if (!g) return simpSelect(schema, p, q);
      const p2 = simplifyExpr(g, p);
      return exprIsSafePredicate(g, p2) ? pushSelect(schema, E.and(q.p, p2), q.q) : simpSelect(schema, p, q);
    }
    if (q.kind === "project") {
      const g = queryTypeOf(schema, q.q);
      if (!g) return simpSelect(schema, p, q);
      if (q.es.every((e) => exprIsSafe(g, e))) {
        return Q.project(q.es, pushSelect(schema, exprSubst(q.es, p), q.q), q.aliases);
      }
      return simpSelect(schema, p, q);
    }
    if (q.kind === "join") {
      const g = queryTypeOf(schema, q.q1), d = queryTypeOf(schema, q.q2);
      if (!g || !d) return simpSelect(schema, p, q);
      const gd = g.concat(d);
      if (!exprIsSafePredicate(gd, q.theta)) return simpSelect(schema, p, q);
      const p2 = simplifyExpr(gd, p);
      const n1 = g.length;
      const pL = exprLowerLeft(n1, p2);
      if (pL && exprIsSafePredicate(g, pL)) return Q.join(q.theta, pushSelect(schema, pL, q.q1), q.q2);
      const pR = exprLowerRight(n1, p2);
      if (pR && exprIsSafePredicate(d, pR)) return Q.join(q.theta, q.q1, pushSelect(schema, pR, q.q2));
      if (isBoolLit(q.theta, true)) return Q.join(p2, q.q1, q.q2);
      return simpSelect(schema, p, q);
    }
    if (q.kind === "unionAll") {
      return Q.unionAll(pushSelect(schema, p, q.q1), pushSelect(schema, p, q.q2));
    }
    if (q.kind === "distinct") return Q.distinct(pushSelect(schema, p, q.q));
    return simpSelect(schema, p, q);
  }

  function fuseProject(schema, es, q, aliases) {
    if (q.kind === "project") {
      const g = queryTypeOf(schema, q.q);
      if (g && q.es.every((e) => exprIsSafe(g, e))) {
        return fuseProject(schema, es.map((e) => exprSubst(q.es, e)), q.q, aliases);
      }
    }
    return simpProject(schema, es, q, aliases);
  }

  function simplifyQuery(schema, q) {
    switch (q.kind) {
      case "table": return q;
      case "select": return pushSelect(schema, q.p, simplifyQuery(schema, q.q));
      case "project": return fuseProject(schema, q.es, simplifyQuery(schema, q.q), q.aliases);
      case "join": return simpJoin(schema, q.theta, simplifyQuery(schema, q.q1), simplifyQuery(schema, q.q2));
      case "unionAll": return Q.unionAll(simplifyQuery(schema, q.q1), simplifyQuery(schema, q.q2));
      case "distinct": return Q.distinct(simplifyQuery(schema, q.q));
      default: return q;
    }
  }

  // ---- SQL formatting & parser for the Cslib.SQL fragment ------------------------------------
  function formatExpr(e, colNames, prec = 0) {
    const wrap = (myPrec, s) => (myPrec < prec ? `(${s})` : s);
    switch (e.kind) {
      case "lit": return formatDatum(e.v);
      case "null": return "NULL";
      case "col": return colNames && colNames[e.i] ? colNames[e.i] : `#${e.i}`;
      case "unary":
        if (e.op === "not") {
          if (e.e.kind === "inList") {
            return wrap(4, `${formatExpr(e.e.e, colNames, 5)} NOT IN (${e.e.vs.map(formatDatum).join(", ")})`);
          }
          return wrap(3, `NOT ${formatExpr(e.e, colNames, 3)}`);
        }
        if (e.op === "neg") {
          const inner = formatExpr(e.e, colNames, 8);
          // Always parenthesize a leading `-` so `-(-x)` never prints as SQL comment `--x`!
          return wrap(7, inner.startsWith("-") ? `-(${inner})` : `-${inner}`);
        }
        if (e.op === "isNull") return wrap(4, `${formatExpr(e.e, colNames, 5)} IS NULL`);
        return wrap(4, `${formatExpr(e.e, colNames, 5)} IS NOT NULL`);
      case "binary":
        if (e.op.kind === "or") return wrap(1, `${formatExpr(e.e1, colNames, 1)} OR ${formatExpr(e.e2, colNames, 2)}`);
        if (e.op.kind === "and") return wrap(2, `${formatExpr(e.e1, colNames, 2)} AND ${formatExpr(e.e2, colNames, 3)}`);
        if (e.op.kind === "cmp") {
          return wrap(4, `${formatExpr(e.e1, colNames, 5)} ${CMP_SQL[e.op.op]} ${formatExpr(e.e2, colNames, 5)}`);
        }
        if (e.op.kind === "concat") {
          return wrap(5, `${formatExpr(e.e1, colNames, 5)} || ${formatExpr(e.e2, colNames, 6)}`);
        }
        if (e.op.kind === "arith") {
          const p = e.op.op === "add" || e.op.op === "sub" ? 5 : 6;
          return wrap(p, `${formatExpr(e.e1, colNames, p)} ${ARITH_SQL[e.op.op]} ${formatExpr(e.e2, colNames, p + 1)}`);
        }
        return "?";
      case "inList":
        return wrap(4, `${formatExpr(e.e, colNames, 5)} IN (${e.vs.map(formatDatum).join(", ")})`);
      case "caseWhen":
        return wrap(8, `CASE WHEN ${formatExpr(e.c, colNames, 0)} THEN ${formatExpr(e.a, colNames, 0)} ELSE ${formatExpr(e.b, colNames, 0)} END`);
      default: return "?";
    }
  }

  // Build unambiguous column reference strings for a FROM/JOIN tree, synthesizing table/subquery
  // aliases whenever a base table appears more than once (self-joins, repeated joins) or a
  // subquery joins another source, and falling back to `#idx` for unaliased computed or duplicate
  // subquery columns so `parseSQL(schema, formatQuery(schema, q))` always round-trips cleanly.
  function buildFromFormat(schema, fromNode) {
    const tableFreq = Object.create(null);
    let sourceCount = 0;
    (function countLeaves(n) {
      if (n.kind === "join") { countLeaves(n.q1); countLeaves(n.q2); }
      else {
        sourceCount++;
        if (n.kind === "table") tableFreq[n.name] = (tableFreq[n.name] || 0) + 1;
      }
    })(fromNode);

    const usedQuals = new Set(Object.keys(schema).map((k) => k.toLowerCase()));
    const tableSeq = Object.create(null);
    let subSeq = 0;

    function freshAlias(base) {
      let idx = (tableSeq[base] || 0) + 1;
      let cand = `${base}_${idx}`;
      while (usedQuals.has(cand.toLowerCase()) || KEYWORDS.has(cand.toUpperCase())) {
        idx++;
        cand = `${base}_${idx}`;
      }
      tableSeq[base] = idx;
      usedQuals.add(cand.toLowerCase());
      return cand;
    }

    function colsForLeaf(node, qual) {
      const meta = queryColMeta(schema, node);
      const localCounts = Object.create(null);
      meta.forEach((c) => {
        if (c.ident) {
          const k = c.ident.toLowerCase();
          localCounts[k] = (localCounts[k] || 0) + 1;
        }
      });
      return meta.map((c) => {
        const usable = c.ident && /^[A-Za-z_][A-Za-z0-9_]*$/.test(c.ident) &&
          !KEYWORDS.has(c.ident.toUpperCase()) && localCounts[c.ident.toLowerCase()] === 1;
        return { qual, ident: usable ? c.ident : null };
      });
    }

    function refsForCols(cols, forceQual) {
      const nameCounts = Object.create(null);
      cols.forEach((c) => {
        if (c.ident) {
          const k = c.ident.toLowerCase();
          nameCounts[k] = (nameCounts[k] || 0) + 1;
        }
      });
      return cols.map((c, idx) => {
        if (!c.ident) return `#${idx}`;
        if (c.qual && (forceQual || nameCounts[c.ident.toLowerCase()] > 1)) {
          return `${c.qual}.${c.ident}`;
        }
        return c.ident;
      });
    }

    function emit(node, isRightChildOfJoin) {
      if (node.kind === "table") {
        const needsAlias = tableFreq[node.name] > 1;
        const alias = needsAlias ? freshAlias(node.name) : null;
        const qual = alias || node.name;
        return { sql: alias ? `${node.name} ${alias}` : node.name, cols: colsForLeaf(node, qual) };
      }
      if (node.kind === "join" && !isRightChildOfJoin) {
        const left = emit(node.q1, false);
        const right = emit(node.q2, true);
        const cols = left.cols.concat(right.cols);
        const refs = refsForCols(cols, true);
        const sql = isBoolLit(node.theta, true)
          ? `${left.sql} CROSS JOIN ${right.sql}`
          : `${left.sql} JOIN ${right.sql} ON ${formatExpr(node.theta, refs, 0)}`;
        return { sql, cols };
      }
      // Subquery (or right-nested join wrapped as subquery)
      let alias = null;
      if (sourceCount > 1) {
        subSeq++;
        alias = `s${subSeq}`;
        while (usedQuals.has(alias.toLowerCase()) || KEYWORDS.has(alias.toUpperCase())) {
          subSeq++;
          alias = `s${subSeq}`;
        }
        usedQuals.add(alias.toLowerCase());
      }
      const innerSql = `(${formatQuery(schema, node)})`;
      return { sql: alias ? `${innerSql} ${alias}` : innerSql, cols: colsForLeaf(node, alias) };
    }

    const built = emit(fromNode, false);
    return { fromSql: built.sql, refs: refsForCols(built.cols, sourceCount > 1) };
  }

  function formatJoinColNames(schema, joinNode) {
    return buildFromFormat(schema, joinNode).refs;
  }

  function formatQuery(schema, q) {
    if (q.kind === "table") return `SELECT * FROM ${q.name}`;
    if (q.kind === "unionAll") {
      // Parenthesize right branch if it is itself a unionAll to keep left-associative structure clear.
      return `${formatQuery(schema, q.q1)} UNION ALL ${formatQuery(schema, q.q2)}`;
    }
    let distinct = false;
    let cur = q;
    if (cur.kind === "distinct") { distinct = true; cur = cur.q; }
    let projNode = null;
    if (cur.kind === "project") { projNode = cur; cur = cur.q; }
    let whereNode = null;
    if (cur.kind === "select") { whereNode = cur; cur = cur.q; }

    const { fromSql, refs } = buildFromFormat(schema, cur);
    const whereStr = whereNode ? ` WHERE ${formatExpr(whereNode.p, refs, 0)}` : "";
    let proj = "*";
    if (projNode) {
      proj = projNode.es.map((e, i) => {
        const s = formatExpr(e, refs, 0);
        const al = projNode.aliases && projNode.aliases[i];
        return al && al !== s && /^[A-Za-z_][A-Za-z0-9_]*$/.test(al) && !KEYWORDS.has(al.toUpperCase())
          ? `${s} AS ${al}` : s;
      }).join(", ");
    }
    return `SELECT ${distinct ? "DISTINCT " : ""}${proj} FROM ${fromSql}${whereStr}`;
  }

  // Tokenizer & recursive-descent SQL parser for the exact Cslib.SQL fragment.
  const KEYWORDS = new Set([
    "SELECT", "DISTINCT", "FROM", "WHERE", "JOIN", "INNER", "CROSS", "ON", "UNION", "ALL",
    "AND", "OR", "NOT", "IS", "NULL", "TRUE", "FALSE", "IN", "CASE", "WHEN", "THEN", "ELSE",
    "END", "AS",
  ]);

  function tokenizeSQL(src) {
    const toks = [];
    let i = 0;
    while (i < src.length) {
      const ch = src[i];
      if (/\s/.test(ch)) { i++; continue; }
      if (ch === "-" && src[i + 1] === "-") {
        while (i < src.length && src[i] !== "\n") i++;
        continue;
      }
      if (ch === ";") { i++; continue; }
      if (ch === "'") {
        let j = i + 1, s = "";
        while (j < src.length) {
          if (src[j] === "'" && src[j + 1] === "'") { s += "'"; j += 2; }
          else if (src[j] === "'") { break; }
          else { s += src[j++]; }
        }
        if (j >= src.length) throw new Error("Unterminated string literal");
        toks.push({ type: "STR", val: s });
        i = j + 1;
        continue;
      }
      if (/[0-9]/.test(ch)) {
        let j = i;
        while (j < src.length && /[0-9]/.test(src[j])) j++;
        toks.push({ type: "INT", val: BigInt(src.slice(i, j)) });
        i = j;
        continue;
      }
      if (ch === "#" && /[0-9]/.test(src[i + 1] || "")) {
        let j = i + 1;
        while (j < src.length && /[0-9]/.test(src[j])) j++;
        toks.push({ type: "POS", val: Number(src.slice(i + 1, j)) });
        i = j;
        continue;
      }
      const two = src.slice(i, i + 2);
      if (["<>", "!=", "<=", ">=", "||"].includes(two)) {
        toks.push({ type: "OP", val: two === "!=" ? "<>" : two });
        i += 2;
        continue;
      }
      if ("=<>+-*/%(),.".includes(ch)) {
        toks.push({ type: "OP", val: ch });
        i++;
        continue;
      }
      if (/[A-Za-z_]/.test(ch)) {
        let j = i;
        while (j < src.length && /[A-Za-z0-9_]/.test(src[j])) j++;
        const raw = src.slice(i, j), up = raw.toUpperCase();
        toks.push(KEYWORDS.has(up) ? { type: "KW", val: up } : { type: "ID", val: raw });
        i = j;
        continue;
      }
      throw new Error(`Unexpected character '${ch}' at position ${i}`);
    }
    return toks;
  }

  function parseSQL(schema, src) {
    const toks = tokenizeSQL(src);
    let pos = 0;
    const peek = () => toks[pos] || null;
    const eatKw = (kw) => {
      const t = peek();
      if (t && t.type === "KW" && t.val === kw) { pos++; return true; }
      return false;
    };
    const needKw = (kw) => {
      if (!eatKw(kw)) throw new Error(`Expected ${kw} near '${peek() ? peek().val : "end of query"}'`);
    };
    const eatOp = (op) => {
      const t = peek();
      if (t && t.type === "OP" && t.val === op) { pos++; return true; }
      return false;
    };
    const needOp = (op) => {
      if (!eatOp(op)) throw new Error(`Expected '${op}' near '${peek() ? peek().val : "end of query"}'`);
    };

    function resolveCol(scope, tbl, name) {
      const matches = [];
      scope.forEach((c, idx) => {
        if (!c.ident) return;
        // Per SQL scoping, an explicit FROM alias shadows the underlying base table name.
        const effTbl = c.hasAlias ? c.alias : c.table;
        const tblOk = !tbl || (effTbl && effTbl.toLowerCase() === tbl.toLowerCase());
        if (tblOk && c.ident.toLowerCase() === name.toLowerCase()) matches.push(idx);
      });
      if (matches.length === 1) return matches[0];
      if (matches.length > 1) {
        throw new Error(`Ambiguous column '${tbl ? tbl + "." : ""}${name}' — qualify it with a table or alias`);
      }
      const avail = scope.map((c, idx) => {
        if (!c.ident) return `#${idx}`;
        const q = c.hasAlias ? c.alias : c.table;
        return q ? `${q}.${c.ident}` : c.ident;
      }).join(", ");
      throw new Error(`Unknown column '${tbl ? tbl + "." : ""}${name}' (available: ${avail})`);
    }

    function parseDatumLiteral() {
      if (eatKw("NULL")) return null;
      if (eatKw("TRUE")) return vBool(true);
      if (eatKw("FALSE")) return vBool(false);
      const neg = eatOp("-");
      const t = peek();
      if (t && t.type === "INT") { pos++; return vInt(neg ? -t.val : t.val); }
      if (!neg && t && t.type === "STR") { pos++; return vText(t.val); }
      throw new Error(`Expected literal inside IN (...) near '${t ? t.val : "end"}'`);
    }

    function parseExpr(scope) { return parseOr(scope); }
    function parseOr(scope) {
      let left = parseAnd(scope);
      while (eatKw("OR")) left = E.or(left, parseAnd(scope));
      return left;
    }
    function parseAnd(scope) {
      let left = parseNot(scope);
      while (eatKw("AND")) left = E.and(left, parseNot(scope));
      return left;
    }
    function parseNot(scope) {
      if (eatKw("NOT")) return E.unary("not", parseNot(scope));
      return parseCmp(scope);
    }
    function parseCmp(scope) {
      let left = parseAdd(scope);
      if (eatKw("IS")) {
        if (eatKw("NOT")) { needKw("NULL"); return E.unary("isNotNull", left); }
        needKw("NULL");
        return E.unary("isNull", left);
      }
      const negatedIn = eatKw("NOT");
      if (negatedIn || eatKw("IN")) {
        if (negatedIn) needKw("IN");
        needOp("(");
        const vs = [];
        if (!eatOp(")")) {
          vs.push(parseDatumLiteral());
          while (eatOp(",")) vs.push(parseDatumLiteral());
          needOp(")");
        }
        const inNode = E.inList(left, vs);
        return negatedIn ? E.unary("not", inNode) : inNode;
      }
      const t = peek();
      const cmpMap = { "=": "eq", "<>": "ne", "<": "lt", "<=": "le", ">": "gt", ">=": "ge" };
      if (t && t.type === "OP" && cmpMap[t.val]) {
        pos++;
        return E.cmp(cmpMap[t.val], left, parseAdd(scope));
      }
      return left;
    }
    function parseAdd(scope) {
      let left = parseMul(scope);
      while (true) {
        if (eatOp("+")) left = E.arith("add", left, parseMul(scope));
        else if (eatOp("-")) left = E.arith("sub", left, parseMul(scope));
        else if (eatOp("||")) left = E.concat(left, parseMul(scope));
        else break;
      }
      return left;
    }
    function parseMul(scope) {
      let left = parseUnary(scope);
      while (true) {
        if (eatOp("*")) left = E.arith("mul", left, parseUnary(scope));
        else if (eatOp("/")) left = E.arith("div", left, parseUnary(scope));
        else if (eatOp("%")) left = E.arith("mod", left, parseUnary(scope));
        else break;
      }
      return left;
    }
    function parseUnary(scope) {
      if (eatOp("-")) {
        const inner = parseUnary(scope);
        if (inner.kind === "lit" && inner.v.tag === "int") return E.lit(vInt(-inner.v.val));
        return E.unary("neg", inner);
      }
      return parsePrimary(scope);
    }
    function parsePrimary(scope) {
      if (eatOp("(")) {
        const e = parseExpr(scope);
        needOp(")");
        return e;
      }
      if (eatKw("CASE")) {
        function parseBranches() {
          needKw("WHEN");
          const c = parseExpr(scope);
          needKw("THEN");
          const a = parseExpr(scope);
          if (peek() && peek().type === "KW" && peek().val === "WHEN") {
            return E.caseWhen(c, a, parseBranches());
          }
          needKw("ELSE");
          const b = parseExpr(scope);
          needKw("END");
          return E.caseWhen(c, a, b);
        }
        return parseBranches();
      }
      if (eatKw("NULL")) return { kind: "null", tau: "int", untyped: true };
      if (eatKw("TRUE")) return E.lit(vBool(true));
      if (eatKw("FALSE")) return E.lit(vBool(false));
      const t = peek();
      if (!t) throw new Error("Unexpected end of expression");
      if (t.type === "INT") { pos++; return E.lit(vInt(t.val)); }
      if (t.type === "STR") { pos++; return E.lit(vText(t.val)); }
      if (t.type === "POS") {
        pos++;
        if (t.val < 0 || t.val >= scope.length) {
          throw new Error(`Column position #${t.val} out of range (arity ${scope.length})`);
        }
        return E.col(t.val);
      }
      if (t.type === "ID") {
        pos++;
        if (eatOp(".")) {
          const c = peek();
          if (!c || c.type !== "ID") throw new Error(`Expected column name after '${t.val}.'`);
          pos++;
          return E.col(resolveCol(scope, t.val, c.val));
        }
        return E.col(resolveCol(scope, null, t.val));
      }
      throw new Error(`Unexpected token '${t.val}'`);
    }

    function parseOptAlias() {
      if (eatKw("AS")) {
        const a = peek();
        if (!a || a.type !== "ID") throw new Error("Expected alias identifier after AS");
        pos++;
        return a.val;
      }
      const a = peek();
      if (a && a.type === "ID") { pos++; return a.val; }
      return null;
    }

    function parseFromItem() {
      if (eatOp("(")) {
        const sub = parseUnion();
        needOp(")");
        const alias = parseOptAlias();
        const meta = queryColMeta(schema, sub).map((c) => ({
          ...c, alias, hasAlias: alias !== null,
        }));
        return { q: sub, scope: meta };
      }
      const t = peek();
      if (!t || t.type !== "ID") throw new Error("Expected table name after FROM/JOIN");
      pos++;
      const matchedName = Object.keys(schema).find((k) => k.toLowerCase() === t.val.toLowerCase());
      if (!matchedName) {
        throw new Error(`Unknown table '${t.val}' (tables: ${Object.keys(schema).join(", ")})`);
      }
      const alias = parseOptAlias();
      const scope = schema[matchedName].map((c) => ({
        table: matchedName, alias, hasAlias: alias !== null,
        name: c.name, ident: c.name, type: c.type,
      }));
      return { q: Q.table(matchedName), scope };
    }

    function parseSelect() {
      needKw("SELECT");
      const isDist = eatKw("DISTINCT");
      const projTokens = [];
      let isStar = false;
      if (eatOp("*")) {
        isStar = true;
      } else {
        // Defer parsing projection list until FROM establishes the scope.
        let depth = 0;
        while (pos < toks.length) {
          const t = peek();
          if (t.type === "OP" && t.val === "(") depth++;
          else if (t.type === "OP" && t.val === ")") depth--;
          else if (depth === 0 && t.type === "KW" && t.val === "FROM") break;
          projTokens.push(toks[pos++]);
        }
      }
      needKw("FROM");
      let cur = parseFromItem();
      while (true) {
        if (eatKw("CROSS")) {
          needKw("JOIN");
          const rhs = parseFromItem();
          cur = { q: Q.join(E.lit(vBool(true)), cur.q, rhs.q), scope: cur.scope.concat(rhs.scope) };
        } else if (eatKw("INNER") || eatKw("JOIN")) {
          if (toks[pos - 1].val === "INNER") needKw("JOIN");
          const rhs = parseFromItem();
          const joinedScope = cur.scope.concat(rhs.scope);
          needKw("ON");
          const theta = parseExpr(joinedScope);
          cur = { q: Q.join(theta, cur.q, rhs.q), scope: joinedScope };
        } else break;
      }
      let q = cur.q;
      if (eatKw("WHERE")) q = Q.select(parseExpr(cur.scope), q);
      if (!isStar) {
        // Parse saved projection tokens against cur.scope.
        const savedToks = toks.slice(pos);
        toks.length = 0;
        projTokens.forEach((tk) => toks.push(tk));
        pos = 0;
        const es = [], aliases = [];
        while (pos < toks.length) {
          es.push(parseExpr(cur.scope));
          aliases.push(eatKw("AS") ? (() => {
            const a = peek();
            if (!a || a.type !== "ID") throw new Error("Expected column alias after AS");
            pos++;
            return a.val;
          })() : null);
          if (!eatOp(",")) break;
        }
        if (pos < toks.length) throw new Error(`Unexpected token '${peek().val}' in SELECT list`);
        toks.length = 0;
        savedToks.forEach((tk) => toks.push(tk));
        pos = 0;
        q = Q.project(es, q, aliases);
      }
      if (isDist) q = Q.distinct(q);
      return q;
    }

    function parseUnion() {
      let left = parseSelect();
      while (eatKw("UNION")) {
        if (!eatKw("ALL")) {
          throw new Error("Only UNION ALL is in Cslib.SQL (wrap with SELECT DISTINCT * FROM (... UNION ALL ...) for set union)");
        }
        const right = parseSelect();
        if (queryArity(schema, left) !== queryArity(schema, right)) {
          throw new Error("UNION ALL branches must have equal column count");
        }
        left = Q.unionAll(left, right);
      }
      return left;
    }

    const res = parseUnion();
    if (pos < toks.length) throw new Error(`Unexpected trailing token '${peek().val}'`);
    return inferQueryNulls(schema, res, null);
  }

  // Contextual type inference for bare SQL `NULL` literals (`Expr.null τ`): propagates types from
  // comparisons (`name = NULL`), `||`, arithmetic, boolean connectives, `IN`, `CASE WHEN`, `WHERE`,
  // `JOIN ON`, and `UNION ALL` peers, defaulting unconstrained `NULL`s to `SqlType.int`.
  function knownExprType(ctx, e) {
    switch (e.kind) {
      case "lit": return e.v.tag;
      case "null": return e.untyped ? null : e.tau;
      case "col": return ctx && e.i >= 0 && e.i < ctx.length ? ctx[e.i] : null;
      case "unary":
        if (e.op === "neg") return "int";
        return "bool";
      case "binary":
        if (e.op.kind === "arith") return "int";
        if (e.op.kind === "concat") return "text";
        return "bool";
      case "inList": return "bool";
      case "caseWhen": return knownExprType(ctx, e.a) || knownExprType(ctx, e.b);
      default: return null;
    }
  }

  function knownQueryTypes(schema, q) {
    switch (q.kind) {
      case "table": return schema[q.name].map((c) => c.type);
      case "select": case "distinct": return knownQueryTypes(schema, q.q);
      case "join": return knownQueryTypes(schema, q.q1).concat(knownQueryTypes(schema, q.q2));
      case "project": {
        const inner = knownQueryTypes(schema, q.q);
        return q.es.map((e) => knownExprType(inner, e));
      }
      case "unionAll": {
        const a = knownQueryTypes(schema, q.q1), b = knownQueryTypes(schema, q.q2);
        return a.map((t, i) => t || b[i] || null);
      }
      default: return [];
    }
  }

  function collectColTypeHints(e, arity, out) {
    if (!e) return;
    const set = (idx, t) => { if (t && idx >= 0 && idx < arity && !out[idx]) out[idx] = t; };
    switch (e.kind) {
      case "unary":
        if (e.op === "not" && e.e.kind === "col") set(e.e.i, "bool");
        if (e.op === "neg" && e.e.kind === "col") set(e.e.i, "int");
        collectColTypeHints(e.e, arity, out);
        break;
      case "binary":
        if (e.op.kind === "cmp") {
          const t1 = knownExprType(out, e.e1), t2 = knownExprType(out, e.e2);
          if (e.e1.kind === "col" && t2) set(e.e1.i, t2);
          if (e.e2.kind === "col" && t1) set(e.e2.i, t1);
        } else {
          const req = e.op.kind === "arith" ? "int" : e.op.kind === "concat" ? "text" : "bool";
          if (e.e1.kind === "col") set(e.e1.i, req);
          if (e.e2.kind === "col") set(e.e2.i, req);
        }
        collectColTypeHints(e.e1, arity, out);
        collectColTypeHints(e.e2, arity, out);
        break;
      case "inList": {
        const fv = e.vs.find((d) => d !== null);
        if (e.e.kind === "col" && fv) set(e.e.i, fv.tag);
        collectColTypeHints(e.e, arity, out);
        break;
      }
      case "caseWhen":
        if (e.c.kind === "col") set(e.c.i, "bool");
        collectColTypeHints(e.c, arity, out);
        collectColTypeHints(e.a, arity, out);
        collectColTypeHints(e.b, arity, out);
        break;
      default: break;
    }
  }

  function inferExprNulls(ctx, e, hint) {
    switch (e.kind) {
      case "lit": case "col": return e;
      case "null": return E.null(e.untyped ? (hint || "int") : e.tau);
      case "unary": {
        const h = e.op === "not" ? "bool" : e.op === "neg" ? "int" : null;
        return E.unary(e.op, inferExprNulls(ctx, e.e, h));
      }
      case "binary": {
        if (e.op.kind === "arith") {
          return E.binary(e.op, inferExprNulls(ctx, e.e1, "int"), inferExprNulls(ctx, e.e2, "int"));
        }
        if (e.op.kind === "concat") {
          return E.binary(e.op, inferExprNulls(ctx, e.e1, "text"), inferExprNulls(ctx, e.e2, "text"));
        }
        if (e.op.kind === "and" || e.op.kind === "or") {
          return E.binary(e.op, inferExprNulls(ctx, e.e1, "bool"), inferExprNulls(ctx, e.e2, "bool"));
        }
        // Comparison: unify operand types if either side is known.
        const h = knownExprType(ctx, e.e1) || knownExprType(ctx, e.e2) || "int";
        return E.binary(e.op, inferExprNulls(ctx, e.e1, h), inferExprNulls(ctx, e.e2, h));
      }
      case "inList": {
        const fv = e.vs.find((d) => d !== null);
        const h = (fv ? fv.tag : null) || knownExprType(ctx, e.e) || "int";
        return E.inList(inferExprNulls(ctx, e.e, h), e.vs);
      }
      case "caseWhen": {
        const br = knownExprType(ctx, e.a) || knownExprType(ctx, e.b) || hint || "int";
        return E.caseWhen(
          inferExprNulls(ctx, e.c, "bool"),
          inferExprNulls(ctx, e.a, br),
          inferExprNulls(ctx, e.b, br)
        );
      }
      default: return e;
    }
  }

  function inferQueryNulls(schema, q, colHints) {
    switch (q.kind) {
      case "table": return q;
      case "distinct": return Q.distinct(inferQueryNulls(schema, q.q, colHints));
      case "select": {
        const base = knownQueryTypes(schema, q.q);
        const merged = base.map((t, i) => t || (colHints && colHints[i]) || null);
        collectColTypeHints(q.p, merged.length, merged);
        const inner = inferQueryNulls(schema, q.q, merged);
        const ctx = knownQueryTypes(schema, inner).map((t) => t || "int");
        return Q.select(inferExprNulls(ctx, q.p, "bool"), inner);
      }
      case "project": {
        const base = knownQueryTypes(schema, q.q);
        const inHints = base.slice();
        q.es.forEach((e) => collectColTypeHints(e, inHints.length, inHints));
        const inner = inferQueryNulls(schema, q.q, inHints);
        const ctx = knownQueryTypes(schema, inner).map((t) => t || "int");
        const es = q.es.map((e, i) => inferExprNulls(ctx, e, colHints ? colHints[i] : null));
        return Q.project(es, inner, q.aliases);
      }
      case "join": {
        const k1 = knownQueryTypes(schema, q.q1), k2 = knownQueryTypes(schema, q.q2);
        const n1 = k1.length;
        const merged = k1.concat(k2).map((t, i) => t || (colHints && colHints[i]) || null);
        collectColTypeHints(q.theta, merged.length, merged);
        const l = inferQueryNulls(schema, q.q1, merged.slice(0, n1));
        const r = inferQueryNulls(schema, q.q2, merged.slice(n1));
        const ctx = knownQueryTypes(schema, l).concat(knownQueryTypes(schema, r)).map((t) => t || "int");
        return Q.join(inferExprNulls(ctx, q.theta, "bool"), l, r);
      }
      case "unionAll": {
        const k1 = knownQueryTypes(schema, q.q1), k2 = knownQueryTypes(schema, q.q2);
        const merged = k1.map((t, i) => (colHints && colHints[i]) || t || k2[i] || "int");
        return Q.unionAll(
          inferQueryNulls(schema, q.q1, merged),
          inferQueryNulls(schema, q.q2, merged)
        );
      }
      default: return q;
    }
  }

  // ---- Verified & Unsound Rewrite Catalog + Counterexample Finder ----------------------------
  const DOMAIN_BY_TYPE = {
    int: [null, vInt(0n), vInt(1n), vInt(2n)],
    text: [null, vText("ann"), vText("bob")],
    bool: [null, vBool(false), vBool(true)],
  };

  function generateSmallRows(cols, limit = 14) {
    const out = [];
    function go(idx, acc) {
      if (out.length >= limit) return;
      if (idx === cols.length) { out.push(acc.slice()); return; }
      const dom = DOMAIN_BY_TYPE[cols[idx].type] || [null];
      for (const d of dom) {
        acc.push(d);
        go(idx + 1, acc);
        acc.pop();
        if (out.length >= limit) return;
      }
    }
    go(0, []);
    return out;
  }

  // Deterministic small-table counterexample search over conforming instances.
  function findCounterexample(schema, q1, q2, level = "bag") {
    const tableNames = Object.keys(schema);
    const candidateRows = {};
    tableNames.forEach((t) => { candidateRows[t] = generateSmallRows(schema[t], 12); });

    // Try 0-row, 1-row, and 2-row (including duplicate!) tables, smallest total rows first.
    const tableChoices = (t) => {
      const rs = candidateRows[t];
      const list = [[]];
      for (const r of rs) list.push([r]);
      for (let i = 0; i < Math.min(rs.length, 6); i++) {
        list.push([rs[i], rs[i]]); // duplicate row catches bag-vs-set bugs instantly
        for (let j = i + 1; j < Math.min(rs.length, 6); j++) list.push([rs[i], rs[j]]);
      }
      return list;
    };

    const usedTables = new Set();
    (function collect(q) {
      if (!q) return;
      if (q.kind === "table") usedTables.add(q.name);
      else if (q.kind === "select" || q.kind === "project" || q.kind === "distinct") collect(q.q);
      else if (q.kind === "join" || q.kind === "unionAll") { collect(q.q1); collect(q.q2); }
    })(q1);
    (function collect(q) {
      if (!q) return;
      if (q.kind === "table") usedTables.add(q.name);
      else if (q.kind === "select" || q.kind === "project" || q.kind === "distinct") collect(q.q);
      else if (q.kind === "join" || q.kind === "unionAll") { collect(q.q1); collect(q.q2); }
    })(q2);

    const active = tableNames.filter((t) => usedTables.has(t));
    const choices = active.map(tableChoices);
    let tested = 0;
    const maxTests = 800;

    function testDb(db) {
      tested++;
      const r1 = evalQuery(schema, db, q1);
      const r2 = evalQuery(schema, db, q2);
      if (!relAt(level, r1, r2)) return { found: true, db, r1, r2, tested };
      return null;
    }

    // Check 1-table or 2-table combinations ordered by total row count.
    const tuples = [];
    function build(idx, cur, rows) {
      if (tuples.length >= maxTests) return;
      if (idx === active.length) { tuples.push({ cur: cur.slice(), rows }); return; }
      for (const tbl of choices[idx]) {
        if (rows + tbl.length > 4) continue;
        cur.push(tbl);
        build(idx + 1, cur, rows + tbl.length);
        cur.pop();
      }
    }
    build(0, [], 0);
    tuples.sort((a, b) => a.rows - b.rows);

    for (const item of tuples) {
      if (tested >= maxTests) break;
      const db = {};
      tableNames.forEach((t) => { db[t] = []; });
      active.forEach((t, i) => { db[t] = item.cur[i]; });
      const hit = testDb(db);
      if (hit) return hit;
    }
    return { found: false, tested };
  }

  const DEFAULT_SCHEMA = {
    emp: [{ name: "name", type: "text" }, { name: "dept", type: "int" }],
    dept: [{ name: "id", type: "int" }, { name: "title", type: "text" }],
  };

  function defaultDb() {
    return {
      emp: [
        [vText("ann"), vInt(1n)],
        [vText("bob"), vInt(1n)],
        [vText("cy"), null],
        [vText("ann"), vInt(1n)],
      ],
      dept: [
        [vInt(1n), vText("eng")],
        [vInt(1n), vText("ops")],
        [null, vText("tmp")],
      ],
    };
  }

  const REWRITE_RULES = [
    // ---- Proved sound laws in CslibFrontier/Languages/SQL/ ----
    {
      id: "simplify-push-join",
      sound: true,
      level: "ordered",
      title: "Selection pushdown into JOIN + NOT folding",
      theorem: "Cslib.SQL.Query.equiv_simplify",
      module: "CslibFrontier/Languages/SQL/Simplify",
      guard: "Expr.IsSafePredicate on θ and lowered WHERE predicate",
      beforeSql: "SELECT * FROM emp JOIN dept ON emp.dept = dept.id WHERE NOT (emp.name <> 'ann')",
      afterSql: "SELECT * FROM (SELECT * FROM emp WHERE name = 'ann') JOIN dept ON emp.dept = dept.id",
      note: "Query.simplify rewrites NOT (a <> b) to a = b (evalBinOp_cmp_negate, sound even on NULL) and pushes the left-only safe filter below JOIN (select_join_left).",
    },
    {
      id: "select-merge",
      sound: true,
      level: "ordered",
      title: "Merge nested WHERE into Kleene AND",
      theorem: "Cslib.SQL.Query.select_select",
      module: "CslibFrontier/Languages/SQL/QueryLaws",
      guard: "Outer predicate p satisfies Expr.IsSafePredicate Γ",
      beforeSql: "SELECT * FROM (SELECT * FROM emp WHERE dept = 1) WHERE name = 'ann'",
      afterSql: "SELECT * FROM emp WHERE dept = 1 AND name = 'ann'",
      note: "Holds as an ordered equivalence because name = 'ann' is safe (cannot raise divisionByZero on rows dropped by dept = 1).",
    },
    {
      id: "select-union",
      sound: true,
      level: "ordered",
      title: "Distribute WHERE over UNION ALL",
      theorem: "Cslib.SQL.Query.select_unionAll",
      module: "CslibFrontier/Languages/SQL/QueryLaws",
      guard: "Unconditional (evaluates predicate on identical rows)",
      beforeSql: "SELECT * FROM (SELECT name, dept FROM emp UNION ALL SELECT title, id FROM dept) WHERE dept = 1",
      afterSql: "SELECT name, dept FROM (SELECT * FROM emp WHERE dept = 1) UNION ALL SELECT title, id FROM (SELECT * FROM dept WHERE id = 1)",
      note: "Distributes WHERE into both UNION ALL arms and substitutes safe column projections (select_project).",
    },
    {
      id: "demorgan-3vl",
      sound: true,
      level: "ordered",
      title: "Kleene De Morgan + NULL test negation",
      theorem: "Cslib.SQL.not_evalBinOp_or",
      module: "CslibFrontier/Languages/SQL/Scalar",
      guard: "Unconditional (De Morgan holds on all three Kleene values)",
      beforeSql: "SELECT * FROM emp WHERE NOT (dept = 1 OR dept IS NULL)",
      afterSql: "SELECT * FROM emp WHERE dept <> 1 AND dept IS NOT NULL",
      note: "Unlike excluded middle, De Morgan's laws NOT (a OR b) = NOT a AND NOT b and NOT (x IS NULL) = x IS NOT NULL hold on false, unknown, and true.",
    },
    {
      id: "union-comm-bag",
      sound: true,
      level: "bag",
      title: "Commute UNION ALL (bag-equivalent, not ordered)",
      theorem: "Cslib.SQL.Query.unionAll_comm",
      module: "CslibFrontier/Languages/SQL/QueryLaws",
      guard: "Equiv .bag (multiplicities match; row order differs)",
      beforeSql: "SELECT dept FROM emp UNION ALL SELECT id FROM dept",
      afterSql: "SELECT id FROM dept UNION ALL SELECT dept FROM emp",
      note: "Proved at EquivLevel.bag: identical row multiplicities (including NULL counts) on every conforming database.",
    },
    {
      id: "distinct-select",
      sound: true,
      level: "ordered",
      title: "Push WHERE below DISTINCT",
      theorem: "Cslib.SQL.Query.select_distinct",
      module: "CslibFrontier/Languages/SQL/QueryLaws",
      guard: "Unconditional",
      beforeSql: "SELECT * FROM (SELECT DISTINCT * FROM emp) WHERE dept = 1",
      afterSql: "SELECT DISTINCT * FROM (SELECT * FROM emp WHERE dept = 1)",
      note: "Filtering identical rows gives identical truth values (and errors), so DISTINCT and WHERE commute cleanly.",
    },
    // ---- Classic UNSOUND rewrites caught by Cslib.SQL ----
    {
      id: "unsound-lem",
      sound: false,
      level: "bag",
      title: "UNSOUND: Excluded middle (p OR NOT p ↦ TRUE)",
      theorem: "Cslib.SQL.Truth.unknown_sup_not_unknown",
      module: "CslibFrontier/Languages/SQL/Truth",
      guard: "Refuted whenever column is NULL",
      beforeSql: "SELECT * FROM emp WHERE dept = 1 OR dept <> 1",
      afterSql: "SELECT * FROM emp",
      note: "When dept is NULL, both dept = 1 and dept <> 1 evaluate to unknown, and unknown ⊔ not unknown = unknown, so WHERE drops the row!",
    },
    {
      id: "unsound-mul-zero",
      sound: false,
      level: "bag",
      title: "UNSOUND: Arithmetic annihilation (x * 0 ↦ 0)",
      theorem: "Cslib.SQL.evalBinOp_arith_null_left",
      module: "CslibFrontier/Languages/SQL/Scalar",
      guard: "Omitted from Expr.simplify because NULL * 0 = NULL",
      beforeSql: "SELECT dept * 0 FROM emp",
      afterSql: "SELECT 0 FROM emp",
      note: "Expr.simplify folds x + 0 and x * 1, but refuses to fold x * 0: on a NULL cell, NULL * 0 returns NULL, not 0.",
    },
    {
      id: "unsound-refl",
      sound: false,
      level: "bag",
      title: "UNSOUND: Self-equality elimination (x = x ↦ TRUE)",
      theorem: "Cslib.SQL.CmpOp.eval_eq_ok_true_iff",
      module: "CslibFrontier/Languages/SQL/Scalar",
      guard: "a = b is TRUE iff a ≠ NULL ∧ a = b",
      beforeSql: "SELECT * FROM emp WHERE dept = dept",
      afterSql: "SELECT * FROM emp",
      note: "NULL = NULL evaluates to unknown, so WHERE dept = dept acts like WHERE dept IS NOT NULL instead of a no-op.",
    },
    {
      id: "unsound-bag-dedup",
      sound: false,
      level: "bag",
      title: "UNSOUND: Deduplicating a bag projection",
      theorem: "Cslib.SQL.EquivLevel",
      module: "CslibFrontier/Languages/SQL/QueryEquiv",
      guard: "Set-equivalent only; violates SQL bag semantics",
      beforeSql: "SELECT name, dept FROM emp",
      afterSql: "SELECT DISTINCT name, dept FROM emp",
      note: "A duplicate row in emp has multiplicity 2 in SELECT but multiplicity 1 in SELECT DISTINCT — changing downstream COUNT and JOIN sizes.",
    },
    {
      id: "unsound-unsafe-merge",
      sound: false,
      level: "bag",
      title: "UNSOUND: Merging WHERE without Expr.IsSafePredicate",
      theorem: "Cslib.SQL.Query.select_select",
      module: "CslibFrontier/Languages/SQL/QueryLaws",
      guard: "10 / dept fails divSafe (divisor is a column, not nonzero literal)",
      beforeSql: "SELECT * FROM (SELECT * FROM emp WHERE dept <> 0) WHERE 10 / dept > 2",
      afterSql: "SELECT * FROM emp WHERE dept <> 0 AND 10 / dept > 2",
      note: "Under strict evaluation, the merged AND evaluates 10 / dept on a row with dept = 0 and raises divisionByZero, while the nested query filtered that row out first!",
    },
  ];

  // ---- Presets -------------------------------------------------------------------------------
  const PRESETS = [
    {
      id: "emp-dept",
      label: "emp ⋈ dept join size (Guide)",
      sql: "SELECT * FROM emp JOIN dept ON emp.dept = dept.id",
      db: defaultDb,
      blurb: "Exact example from README.md and the SQL guide: 4 employees joined with 3 departments yield 6 rows (3 × 2 on key 1), while both NULL keys drop because NULL = NULL is unknown.",
    },
    {
      id: "null-trap",
      label: "Kleene NULL trap (p OR NOT p)",
      sql: "SELECT * FROM emp WHERE dept = 1 OR dept <> 1",
      db: defaultDb,
      blurb: "Row 'cy' has dept = NULL: both dept = 1 and dept <> 1 evaluate to unknown, and unknown OR unknown = unknown. WHERE keeps only TRUE rows, so 'cy' vanishes.",
    },
    {
      id: "not-in-null",
      label: "NOT IN with NULL",
      sql: "SELECT * FROM emp WHERE dept NOT IN (2, NULL)",
      db: defaultDb,
      blurb: "Datum.inList_eq_ok: for dept = 1, 1 IN (2, NULL) is FALSE OR UNKNOWN = UNKNOWN, so NOT IN is UNKNOWN and every single row is dropped! Remove NULL from the list to see 3 rows return.",
    },
    {
      id: "bag-distinct",
      label: "Bag duplicates vs. DISTINCT",
      sql: "SELECT DISTINCT name, dept FROM emp",
      db: () => ({
        emp: [
          [vText("ann"), vInt(1n)],
          [vText("cy"), null],
          [vText("ann"), vInt(1n)],
          [vText("cy"), null],
        ],
        dept: defaultDb().dept,
      }),
      blurb: "Query.eval keeps duplicate rows as a bag; only DISTINCT deduplicates (List.dedup), treating two rows with NULL in the same column as duplicates — unlike JOIN ON, which treats NULL = NULL as unknown!",
    },
    {
      id: "self-join",
      label: "Self-join (= F₂ moment)",
      sql: "SELECT e1.name, e2.name, e1.dept FROM emp e1 JOIN emp e2 ON e1.dept = e2.dept",
      db: defaultDb,
      blurb: "Cslib.Streaming.joinSize_self: joining emp with itself on dept returns ∑_k count(k)² = 3² = 9 pairs for dept = 1 (the second frequency moment F₂ of non-null keys), plus 0 for 'cy'.",
    },
    {
      id: "union-pushdown",
      label: "UNION ALL + Simplify pushdown",
      sql: "SELECT * FROM (SELECT name, dept FROM emp UNION ALL SELECT title, id FROM dept) WHERE NOT (dept <> 1)",
      db: defaultDb,
      blurb: "Click 'Apply Query.simplify' below to watch the certified simplifier rewrite NOT (dept <> 1) to dept = 1 and push it through both UNION ALL branches and projections!",
    },
    {
      id: "strict-div",
      label: "Strict division & IsSafe guard",
      sql: "SELECT * FROM (SELECT * FROM emp WHERE dept <> 0) WHERE 10 / dept > 2",
      db: () => ({
        emp: [
          [vText("ann"), vInt(2n)],
          [vText("zero"), vInt(0n)],
          [vText("cy"), null],
        ],
        dept: defaultDb().dept,
      }),
      blurb: "10 / 2 = 5 > 2 keeps 'ann'; 'zero' is removed by the inner WHERE; 'cy' yields NULL / 0-free NULL > 2 = unknown. Notice Query.simplify refuses to merge the two WHERE clauses because 10 / dept fails divSafe!",
    },
  ];

  // ---- Interactive DOM view ------------------------------------------------------------------
  function parseCellInput(raw, colType) {
    const trimmed = raw.trim();
    if (trimmed === "" || trimmed.toUpperCase() === "NULL") return { ok: true, val: null };
    if (colType === "int") {
      if (!/^-?[0-9]+$/.test(trimmed)) return { ok: false, err: "Enter an integer or NULL" };
      return { ok: true, val: vInt(BigInt(trimmed)) };
    }
    if (colType === "bool") {
      const up = trimmed.toUpperCase();
      if (up === "TRUE" || up === "1") return { ok: true, val: vBool(true) };
      if (up === "FALSE" || up === "0") return { ok: true, val: vBool(false) };
      return { ok: false, err: "Enter TRUE, FALSE, or NULL" };
    }
    const unq = trimmed.startsWith("'") && trimmed.endsWith("'") && trimmed.length >= 2
      ? trimmed.slice(1, -1).replace(/''/g, "'") : trimmed;
    return { ok: true, val: vText(unq) };
  }

  function truthBadgeHtml(esc, verdict) {
    if (verdict === "true") return `<span class="badge badge-good">✓ TRUE · keep</span>`;
    if (verdict === "false") return `<span class="badge badge-bad">✕ FALSE · drop</span>`;
    if (verdict === "unknown") return `<span class="badge badge-warn">? UNKNOWN · drop</span>`;
    return `<span class="badge badge-bad">! ${esc(verdict)}</span>`;
  }

  function datumCellHtml(esc, d) {
    if (d === null) return `<span class="sql-null">NULL</span>`;
    if (d.tag === "int") return `<span class="mono num">${esc(d.val.toString())}</span>`;
    if (d.tag === "bool") return `<span class="mono">${d.val ? "TRUE" : "FALSE"}</span>`;
    return `<span class="mono">'${esc(d.val)}'</span>`;
  }

  function buildLeanEvalSnippet(schema, db, sqlStr, q) {
    const rowLit = (r) => `![${r.map(formatDatumLean).join(", ")}]`;
    const empRows = (db.emp || []).map(rowLit).join(",\n      ");
    const deptRows = (db.dept || []).map(rowLit).join(",\n      ");
    const exprLean = (e) => {
      switch (e.kind) {
        case "lit":
          if (e.v.tag === "int") return `.lit (.int ${e.v.val < 0n ? `(${e.v.val})` : e.v.val})`;
          if (e.v.tag === "text") return `.lit (.text ${JSON.stringify(e.v.val)})`;
          return `.lit (.bool ${e.v.val})`;
        case "null": return `.null .${e.tau}`;
        case "col": return `.col ${e.i}`;
        case "unary": return `.unary .${e.op} (${exprLean(e.e)})`;
        case "binary":
          if (e.op.kind === "and" || e.op.kind === "or" || e.op.kind === "concat") {
            return `.binary .${e.op.kind} (${exprLean(e.e1)}) (${exprLean(e.e2)})`;
          }
          return `.binary (.${e.op.kind} .${e.op.op}) (${exprLean(e.e1)}) (${exprLean(e.e2)})`;
        case "inList": return `.inList (${exprLean(e.e)}) [${e.vs.map(formatDatumLean).join(", ")}]`;
        case "caseWhen": return `.caseWhen (${exprLean(e.c)}) (${exprLean(e.a)}) (${exprLean(e.b)})`;
        default: return "sorry";
      }
    };
    const queryLean = (node) => {
      switch (node.kind) {
        case "table": return `.table Tbl.${node.name}`;
        case "select": return `.select (${exprLean(node.p)}) (${queryLean(node.q)})`;
        case "project": return `.project ![${node.es.map(exprLean).join(", ")}] (${queryLean(node.q)})`;
        case "join": return `.join (${exprLean(node.theta)}) (${queryLean(node.q1)}) (${queryLean(node.q2)})`;
        case "unionAll": return `.unionAll (${queryLean(node.q1)}) (${queryLean(node.q2)})`;
        case "distinct": return `.distinct (${queryLean(node.q)})`;
        default: return "";
      }
    };
    const res = evalQuery(schema, db, q);
    const arity = queryArity(schema, q);
    const sqlComment = String(sqlStr).split(/\r?\n/).map((ln, i) =>
      i === 0 ? `-- SQL: ${ln}` : `--      ${ln}`).join("\n");
    const expect = res.ok
      ? `example : ((q.eval D).toOption.map List.length) = some ${res.val.length} := by decide`
      : res.sandboxLimit
        ? `-- Sandbox row limit exceeded (${res.count} > ${res.limit}); evaluate directly in Lean:`
        : `example : (q.eval D).toOption = none := by decide -- EvalError.${res.err}`;
    return [
      `import CslibFrontier.Languages.SQL.JoinSize`,
      `import CslibFrontier.Languages.SQL.Simplify`,
      `open Cslib.SQL Cslib.SQL.Query`,
      ``,
      `inductive Tbl | emp | dept deriving DecidableEq`,
      `instance : Fintype Tbl := ⟨{.emp, .dept}, fun t => by cases t <;> decide⟩`,
      ``,
      `abbrev S : DbSchema where`,
      `  Table := Tbl`,
      `  arity _ := 2`,
      `  columns`,
      `    | .emp  => ![⟨some "emp", "name", .text⟩, ⟨some "emp", "dept", .int⟩]`,
      `    | .dept => ![⟨some "dept", "id", .int⟩, ⟨some "dept", "title", .text⟩]`,
      ``,
      `abbrev D : Database S`,
      `  | .emp  => [${empRows}]`,
      `  | .dept => [${deptRows}]`,
      ``,
      sqlComment,
      `abbrev q : Query S ${arity} := ${queryLean(q)}`,
      expect,
      `example : Query.Equiv .ordered q q.simplify := Query.equiv_simplify q`,
    ].join("\n");
  }

  function mount(container, ctx) {
    const { esc, apiLink, guideLink, copyText, leanWebUrl, snippets, setPresetHash } = ctx;
    const schema = DEFAULT_SCHEMA;
    let state = {
      presetId: "emp-dept",
      db: defaultDb(),
      sql: PRESETS[0].sql,
      blurb: PRESETS[0].blurb,
      selectedRuleId: REWRITE_RULES[0].id,
      cellError: null,
      lastCex: null,
    };
    let sqlDebounce = null;
    const cexCache = new Map();

    function loadPreset(id) {
      const p = PRESETS.find((x) => x.id === id) || PRESETS[0];
      state.presetId = p.id;
      state.db = p.db();
      state.sql = p.sql;
      state.blurb = p.blurb;
      state.cellError = null;
      setPresetHash("sql", p.id);
      render();
    }

    function renderTableEditor(tName) {
      const cols = schema[tName];
      const rows = state.db[tName];
      const head = cols.map((c) =>
        `<th scope="col">${esc(c.name)} <span class="muted mono">${esc(c.type)}</span></th>`).join("");
      const body = rows.map((r, rIdx) => {
        const tds = r.map((d, cIdx) => {
          const raw = d === null ? "NULL" : d.tag === "text" ? d.val : d.tag === "int" ? d.val.toString() : (d.val ? "TRUE" : "FALSE");
          return `<td><input class="cell-input mono${d === null ? " is-null" : ""}" type="text" ` +
            `data-tbl="${esc(tName)}" data-row="${rIdx}" data-col="${cIdx}" ` +
            `aria-label="${esc(tName)} row ${rIdx + 1} ${esc(cols[cIdx].name)}" value="${esc(raw)}"></td>`;
        }).join("");
        return `<tr>${tds}<td class="r"><button class="icon-btn" type="button" data-del-tbl="${esc(tName)}" data-del-row="${rIdx}" aria-label="Delete row ${rIdx + 1} from ${esc(tName)}" title="Delete row">×</button></td></tr>`;
      }).join("");
      return `<div class="card subcard">
        <div class="card-head">
          <h3><code>${esc(tName)}</code> <span class="muted small">(${rows.length} row${rows.length === 1 ? "" : "s"}, bag)</span></h3>
          <div class="btn-row">
            <button class="chip" type="button" data-add-tbl="${esc(tName)}">+ Row</button>
            <button class="chip" type="button" data-null-tbl="${esc(tName)}">+ NULL row</button>
          </div>
        </div>
        <div class="table-scroll"><table class="compact">
          <thead><tr>${head}<th scope="col" class="r" aria-label="Actions"></th></tr></thead>
          <tbody>${body || `<tr><td colspan="${cols.length + 1}" class="empty">Empty table (0 rows)</td></tr>`}</tbody>
        </table></div>
      </div>`;
    }

    function renderKleeneReference() {
      const cells = (fn) => TRUTH_VALUES.map((a) =>
        `<tr><th scope="row" class="mono">${a[0].toUpperCase()}</th>` +
        TRUTH_VALUES.map((b) => {
          const v = fn(a, b);
          return `<td class="mono tv-${v}">${v[0].toUpperCase()}</td>`;
        }).join("") + `</tr>`).join("");
      return `<details class="card subcard">
        <summary><strong>Reference: Kleene 3-valued truth tables</strong>
          <span class="muted small">(<code>false &lt; unknown &lt; true</code>, ${apiLink("CslibFrontier/Languages/SQL/Truth", "Cslib.SQL.Truth", "Cslib.SQL.Truth")})</span></summary>
        <div class="grid-3" style="margin-top:10px">
          <div><div class="small"><b>AND</b> = min (<code>⊓</code>)</div>
            <table class="truth-tbl"><thead><tr><th></th><th>F</th><th>U</th><th>T</th></tr></thead><tbody>${cells(truthAnd)}</tbody></table></div>
          <div><div class="small"><b>OR</b> = max (<code>⊔</code>)</div>
            <table class="truth-tbl"><thead><tr><th></th><th>F</th><th>U</th><th>T</th></tr></thead><tbody>${cells(truthOr)}</tbody></table></div>
          <div><div class="small"><b>NOT</b> &amp; <b>WHERE</b> (<code>isTrue</code>)</div>
            <table class="truth-tbl"><thead><tr><th>x</th><th>NOT x</th><th>WHERE keeps?</th></tr></thead><tbody>
              <tr><td class="mono tv-false">F</td><td class="mono tv-true">T</td><td>no</td></tr>
              <tr><td class="mono tv-unknown">U</td><td class="mono tv-unknown">U</td><td><b>no</b> (NULL trap!)</td></tr>
              <tr><td class="mono tv-true">T</td><td class="mono tv-false">F</td><td><b>yes</b></td></tr>
            </tbody></table></div>
        </div>
      </details>`;
    }

    function render() {
      if (sqlDebounce !== null) { clearTimeout(sqlDebounce); sqlDebounce = null; }
      let parsed = null, parseErr = null;
      try { parsed = parseSQL(schema, state.sql); } catch (e) { parseErr = e.message; }

      let evalOut = null, simplified = null, simplifiedSql = null, qType = null;
      if (parsed) {
        evalOut = evalQueryWithTrace(schema, state.db, parsed);
        qType = queryTypeOf(schema, parsed);
        simplified = simplifyQuery(schema, parsed);
        simplifiedSql = formatQuery(schema, simplified);
      }

      const rule = REWRITE_RULES.find((r) => r.id === state.selectedRuleId) || REWRITE_RULES[0];
      const rq1 = parseSQL(schema, rule.beforeSql);
      const rq2 = parseSQL(schema, rule.afterSql);
      const curR1 = evalQuery(schema, state.db, rq1);
      const curR2 = evalQuery(schema, state.db, rq2);
      const curCapped = Boolean((curR1 && curR1.sandboxLimit) || (curR2 && curR2.sandboxLimit));
      const curAgree = curCapped ? null : relAt(rule.level, curR1, curR2);
      let cex = cexCache.get(rule.id);
      if (!cex) {
        cex = findCounterexample(schema, rq1, rq2, rule.level);
        cexCache.set(rule.id, cex);
      }
      state.lastCex = cex.found ? cex.db : null;

      const presetBtns = PRESETS.map((p) =>
        `<button class="chip" type="button" data-preset="${esc(p.id)}" aria-pressed="${p.id === state.presetId}">${esc(p.label)}</button>`
      ).join("");

      let resultHtml = "";
      if (parseErr) {
        resultHtml = `<div class="callout callout-bad"><b>Parse error:</b> ${esc(parseErr)}</div>`;
      } else if (evalOut.result.sandboxLimit) {
        resultHtml = `<div class="callout callout-warn"><b>Interactive row cap:</b> intermediate result would materialize <b>${evalOut.result.count.toLocaleString("en-US")}</b> rows (browser sandbox cap: ${evalOut.result.limit.toLocaleString("en-US")}). This is a UI responsiveness guard, not a <code>Cslib.SQL.EvalError</code>.</div>`;
      } else if (!evalOut.result.ok) {
        resultHtml = `<div class="callout callout-bad"><b>Strict evaluation error:</b> <code>EvalError.${esc(evalOut.result.err)}</code> — ` +
          `in ${apiLink("CslibFrontier/Languages/SQL/Query", "Cslib.SQL.Query.eval", "Query.eval")}, the first row error fails the entire query (division by zero is never coerced to <code>NULL</code>).</div>`;
      } else {
        const rows = evalOut.result.val;
        const colNames = formatColNames(evalOut.colMeta);
        const dupMap = bagCounts(rows);
        const dupTotal = rows.length - dupMap.size;
        const head = colNames.map((n, i) =>
          `<th scope="col">${esc(n)}${qType ? ` <span class="muted mono">${esc(qType[i])}</span>` : ""}</th>`).join("");
        const shownRows = rows.slice(0, MAX_RENDER_ROWS);
        const body = shownRows.map((r) => {
          const mult = dupMap.get(rowKey(r));
          return `<tr>${r.map((d) => `<td>${datumCellHtml(esc, d)}</td>`).join("")}` +
            `<td class="r">${mult > 1 ? `<span class="pill">×${mult} in bag</span>` : `<span class="muted small">×1</span>`}</td></tr>`;
        }).join("");
        resultHtml = `<div class="result-meta small">
          <span><b>${rows.length}</b> result row${rows.length === 1 ? "" : "s"} (${dupMap.size} distinct${dupTotal > 0 ? `, ${dupTotal} duplicate` : ""})</span>
          <span>${qType ? `<span class="badge badge-good">✓ Well-typed</span>` : `<span class="badge badge-warn">Ill-typed</span>`}</span>
        </div>
        <div class="table-scroll"><table class="compact">
          <thead><tr>${head}<th scope="col" class="r">Bag mult.</th></tr></thead>
          <tbody>${body || `<tr><td colspan="${colNames.length + 1}" class="empty">0 rows returned</td></tr>`}</tbody>
        </table></div>
        ${rows.length > MAX_RENDER_ROWS ? `<p class="small muted">Showing first ${MAX_RENDER_ROWS} of ${rows.length} result rows (counts above cover the full bag).</p>` : ""}`;
      }

      // Join-size frequency breakdown panel
      let joinHtml = "";
      if (evalOut && evalOut.joinInfo) {
        const ji = evalOut.joinInfo;
        const maxC = Math.max(1, ...ji.entries.map((e) => Math.max(e.cL, e.cR, e.prod)));
        const rows = ji.entries.map((e) => `<tr>
          <td class="mono">${esc(e.label)}</td>
          <td class="r num">${e.cL}</td>
          <td class="r num">${e.cR}</td>
          <td class="r num"><b>${e.prod}</b></td>
          <td><div class="bar-track"><span class="bar-fill" style="width:${(100 * e.prod / maxC).toFixed(1)}%;background:var(--s1)"></span></div></td>
        </tr>`).join("");
        const nullRow = (ji.leftNulls > 0 || ji.rightNulls > 0)
          ? `<tr class="muted-row"><td><span class="sql-null">NULL</span></td>
              <td class="r num">${ji.leftNulls}</td><td class="r num">${ji.rightNulls}</td>
              <td class="r num"><b>0</b> <span class="muted">(not ${ji.leftNulls * ji.rightNulls})</span></td>
              <td class="small muted"><code>NULL = NULL → unknown</code> (dropped)</td></tr>`
          : "";
        const formula = ji.entries.map((e) => `${e.cL}·${e.cR}`).join(" + ") || "0";
        const thmLink = ji.sameKeyType
          ? (ji.bothTables
            ? apiLink("CslibFrontier/Languages/SQL/JoinSize", "Cslib.SQL.Query.eval_join_table_eqCols_length_eq_joinSize_filterMap", "eval_join_table_eqCols_length_eq_joinSize_filterMap")
            : apiLink("CslibFrontier/Languages/SQL/JoinSize", "Cslib.SQL.Query.eval_join_eqCols_length_eq_joinSize_filterMap_of_typeOf", "eval_join_eqCols_length_eq_joinSize_filterMap_of_typeOf"))
          : apiLink("CslibFrontier/Languages/SQL/JoinSize", "Cslib.SQL.Query.length_eq_joinSize_filterMap_of_eval_join_eqCols_eq_ok", "length_eq_joinSize_filterMap_of_eval_join_eqCols_eq_ok");
        const outerNote = ji.hasOuterFilterOrDistinct
          ? ` <b>(counts the inner <code>JOIN</code> output before outer <code>WHERE</code> / <code>DISTINCT</code>)</b>`
          : "";
        const nullThmNote = !ji.sameKeyType
          ? ""
          : ji.nullWouldInflate
            ? ` Counting <code>NULL = NULL</code> would wrongly predict <b>${ji.joinSizeWithNull}</b>; ${apiLink("CslibFrontier/Languages/SQL/JoinSize", "Cslib.SQL.Query.eval_join_eqCols_length_eq_joinSize", "eval_join_eqCols_length_eq_joinSize")} requires at least one side to have no <code>NULL</code> key.`
            : ` At most one side has a <code>NULL</code> key, so ${apiLink("CslibFrontier/Languages/SQL/JoinSize", "Cslib.SQL.Query.eval_join_eqCols_length_eq_joinSize", "eval_join_eqCols_length_eq_joinSize")} agrees.`;
        joinHtml = `<div class="card subcard">
          <div class="card-head">
            <h3>Equijoin Row-Count Certificate: <code>∑ count_L(k) · count_R(k) = ${ji.joinSizeNonNull}</code></h3>
            <span class="small">${thmLink}</span>
          </div>
          <p class="small">Joining <code>${esc(ji.leftCol)}</code> (${ji.leftLen} rows) = <code>${esc(ji.rightCol)}</code> (${ji.rightLen} rows)${outerNote}:
            non-null key inner product is <code>${esc(formula)} = ${ji.joinSizeNonNull}</code>
            (${apiLink("CslibFrontier/Computability/Streaming/Frequency", "Cslib.Streaming.joinSize", "Cslib.Streaming.joinSize")}).${nullThmNote}</p>
          <div class="table-scroll"><table class="compact">
            <thead><tr><th>Key <code>k</code></th><th class="r">count<sub>L</sub>(k)</th><th class="r">count<sub>R</sub>(k)</th><th class="r">Matches</th><th>Contribution</th></tr></thead>
            <tbody>${rows}${nullRow}</tbody>
          </table></div>
        </div>`;
      }

      // Per-row Kleene predicate trace
      let traceHtml = "";
      if (evalOut && evalOut.rowTraces) {
        const rows = evalOut.rowTraces.map((t) => {
          const rowSummary = `(${t.row.map(formatDatum).join(", ")})`;
          const why = t.atoms.map((a) => `<code>${esc(a.detail)} → ${esc(a.outcome)}</code>`).join(", ") ||
            `<code>→ ${esc(t.verdict.toUpperCase())}</code>`;
          return `<tr><td class="mono small">${esc(rowSummary)}</td><td>${truthBadgeHtml(esc, t.verdict)}</td><td class="small">${why}</td></tr>`;
        }).join("");
        traceHtml = `<div class="card subcard">
          <div class="card-head">
            <h3>Kleene 3-Valued Row Trace <span class="muted small mono">${esc(evalOut.traceLabel)}</span></h3>
            <span class="small">${apiLink("CslibFrontier/Languages/SQL/Expr", "Cslib.SQL.Expr.evalTruth", "Expr.evalTruth")} · ${apiLink("CslibFrontier/Languages/SQL/Query", "Cslib.SQL.Expr.filterRows", "Expr.filterRows")}</span>
          </div>
          <div class="table-scroll"><table class="compact">
            <thead><tr><th>Candidate row</th><th>3-valued verdict</th><th>Sub-expression evaluation</th></tr></thead>
            <tbody>${rows || `<tr><td colspan="3" class="empty">No input rows evaluated</td></tr>`}</tbody>
          </table></div>
          ${evalOut.traceTotal > MAX_TRACE_ROWS ? `<p class="small muted">Showing first ${MAX_TRACE_ROWS} of ${evalOut.traceTotal} candidate rows.</p>` : ""}
        </div>`;
      }

      // Simplify banner for current query
      let simpHtml = "";
      if (parsed && simplifiedSql) {
        const changed = simplifiedSql.trim() !== formatQuery(schema, parsed).trim();
        simpHtml = `<div class="simp-box small">
          <div><b>Certified simplifier</b> (${apiLink("CslibFrontier/Languages/SQL/Simplify", "Cslib.SQL.Query.equiv_simplify", "Query.equiv_simplify")}):
            <code>${esc(simplifiedSql)}</code>
            ${changed ? `<span class="badge badge-good">rewritten (Equiv .ordered)</span>` : `<span class="muted">(already in normal form or blocked by IsSafe guard)</span>`}
          </div>
          ${changed ? `<button class="chip" type="button" id="sql-apply-simp">Apply Query.simplify</button>` : ""}
        </div>`;
      }

      // Rewrite Explorer options
      const ruleOptions = REWRITE_RULES.map((r) =>
        `<option value="${esc(r.id)}"${r.id === rule.id ? " selected" : ""}>${r.sound ? "✓ [Proved] " : "✕ [Unsound] "}${esc(r.title)}</option>`
      ).join("");

      const fmtOutcome = (r) => r.ok
        ? `${r.val.length} row(s): [${r.val.map((row) => `(${row.map(formatDatum).join(", ")})`).join(", ")}]`
        : `ERROR (${r.err})`;

      let cexHtml = "";
      if (cex.found) {
        const dbDesc = Object.entries(cex.db).filter(([, rs]) => rs.length > 0)
          .map(([t, rs]) => `${t} = [${rs.map((r) => `(${r.map(formatDatum).join(", ")})`).join(", ")}]`).join("; ") || "all tables empty";
        cexHtml = `<div class="callout callout-bad">
          <div class="card-head" style="margin-bottom:4px">
            <b>Counterexample found after ${cex.tested} conforming database(s)!</b>
            <button class="chip" type="button" id="sql-load-cex">Load counterexample &amp; query</button>
          </div>
          <div class="small">Instance: <code>${esc(dbDesc)}</code></div>
          <div class="small">Before → <code>${esc(fmtOutcome(cex.r1))}</code></div>
          <div class="small">After &nbsp;→ <code>${esc(fmtOutcome(cex.r2))}</code></div>
        </div>`;
      } else {
        cexHtml = `<div class="callout callout-good small">
          <b>0 counterexamples</b> across all <b>${cex.tested}</b> enumerated small conforming databases
          (containing <code>NULL</code>, integers including <code>0</code>, duplicate rows, and empty tables) at <code>EquivLevel.${esc(rule.level)}</code> —
          and proved for <em>all</em> conforming databases by ${apiLink(rule.module, rule.theorem, rule.theorem)}.
        </div>`;
      }

      container.innerHTML = `
        <div class="lab-intro">
          <div>
            <h2>3-Valued Bag SQL &amp; Verified Rewrite Lab</h2>
            <p class="sub">Executable mirror of <code>Cslib.SQL</code>: Kleene three-valued predicates
              (<code>false &lt; unknown &lt; true</code>), bag semantics, strict division errors,
              equijoin frequency counts, and proof-producing query rewrites.</p>
          </div>
          <div class="links">
            ${guideLink("SQL-Query-Semantics/", "Guide: SQL Query Semantics")}
            ${apiLink("CslibFrontier/Languages/SQL/Query", "Cslib.SQL.Query.eval", "Query.eval")}
            ${apiLink("CslibFrontier/Languages/SQL/JoinSize", "Cslib.SQL.Query.eval_join_table_eqCols_length_eq_joinSize_filterMap", "JoinSize")}
            ${apiLink("CslibFrontier/Languages/SQL/Simplify", "Cslib.SQL.Query.simplify", "Query.simplify")}
          </div>
        </div>

        <div class="controls"><span class="small muted">Presets:</span><div class="chips">${presetBtns}</div></div>
        <p class="callout small">${esc(state.blurb)}</p>

        <div class="grid-2">
          ${renderTableEditor("emp")}
          ${renderTableEditor("dept")}
        </div>
        ${state.cellError ? `<div class="callout callout-bad small">${esc(state.cellError)}</div>` : ""}

        <div class="card" style="margin-top:14px">
          <div class="card-head">
            <label for="sql-input"><strong>SQL Query</strong> <span class="muted small">(SELECT / DISTINCT / WHERE / JOIN ON / CROSS JOIN / UNION ALL / IN / CASE)</span></label>
            <div class="btn-row">
              <button class="chip" type="button" id="sql-copy-lean">Copy Lean <code>decide</code></button>
              <a class="chip" href="${esc(leanWebUrl(snippets.sql))}" target="_blank" rel="noopener">Open excerpt in Lean 4 Web ↗</a>
            </div>
          </div>
          <textarea id="sql-input" class="code-input mono" rows="2" spellcheck="false">${esc(state.sql)}</textarea>
          <div class="btn-row" style="margin-top:8px">
            <span class="small muted">Quick insert:</span>
            <button class="chip" type="button" data-q="SELECT * FROM emp WHERE dept <> 1">WHERE dept &lt;&gt; 1</button>
            <button class="chip" type="button" data-q="SELECT * FROM emp WHERE dept IS NULL">WHERE dept IS NULL</button>
            <button class="chip" type="button" data-q="SELECT dept / 0 FROM emp">SELECT dept / 0</button>
            <button class="chip" type="button" data-q="SELECT CASE WHEN dept = 1 THEN name ELSE 'unassigned' END AS who FROM emp">CASE WHEN</button>
          </div>
          ${simpHtml}
          <div style="margin-top:12px">${resultHtml}</div>
        </div>

        <div class="stack" style="margin-top:14px">
          ${joinHtml}
          ${traceHtml}
          ${renderKleeneReference()}
        </div>

        <div class="card" style="margin-top:16px">
          <div class="card-head">
            <h3>Verified Rewrite Explorer &amp; Unsound-Rewrite Counterexample Finder</h3>
            <span class="small">${apiLink("CslibFrontier/Languages/SQL/QueryLaws", "Cslib.SQL.Query.select_select", "QueryLaws")} · ${apiLink("CslibFrontier/Languages/SQL/QueryEquiv", "Cslib.SQL.Query.Equiv", "Query.Equiv")}</span>
          </div>
          <div class="controls" style="margin-top:8px">
            <label for="sql-rule-select" class="small">Transformation:</label>
            <select id="sql-rule-select" style="flex:1 1 220px;min-width:0;max-width:100%">${ruleOptions}</select>
            <button class="chip" type="button" id="sql-try-before">Run Before</button>
            <button class="chip" type="button" id="sql-try-after">Run After</button>
          </div>
          <div class="grid-2" style="margin-bottom:10px">
            <div class="code-box"><div class="small muted">Before (<code>q₁</code>)</div><code class="mono">${esc(rule.beforeSql)}</code></div>
            <div class="code-box"><div class="small muted">After (<code>q₂</code>)</div><code class="mono">${esc(rule.afterSql)}</code></div>
          </div>
          <p class="small" style="margin:0 0 8px"><b>Side condition:</b> ${esc(rule.guard)} ·
            <b>Lean reference:</b> ${apiLink(rule.module, rule.theorem, rule.theorem)} ·
            <b>On current tables:</b> ${curCapped
              ? `<span class="badge badge-warn">Skipped (&gt; ${MAX_SANDBOX_ROWS.toLocaleString("en-US")}-row sandbox cap)</span>`
              : curAgree
                ? `<span class="badge badge-good">✓ Match (${esc(rule.level)})</span>`
                : `<span class="badge badge-bad">✕ Diverge on current tables!</span>`}</p>
          <p class="small muted" style="margin:0 0 10px">${esc(rule.note)}</p>
          ${cexHtml}
        </div>
      `;

      // Wire handlers
      container.querySelectorAll("[data-preset]").forEach((b) => {
        b.onclick = () => loadPreset(b.dataset.preset);
      });
      container.querySelectorAll(".cell-input").forEach((inp) => {
        inp.onchange = () => {
          const tbl = inp.dataset.tbl, r = Number(inp.dataset.row), c = Number(inp.dataset.col);
          const parsedCell = parseCellInput(inp.value, schema[tbl][c].type);
          if (!parsedCell.ok) {
            state.cellError = `${tbl}.${schema[tbl][c].name}: ${parsedCell.err}`;
          } else {
            state.cellError = null;
            state.db[tbl][r][c] = parsedCell.val;
          }
          render();
        };
      });
      container.querySelectorAll("[data-del-tbl]").forEach((b) => {
        b.onclick = () => {
          state.db[b.dataset.delTbl].splice(Number(b.dataset.delRow), 1);
          render();
        };
      });
      container.querySelectorAll("[data-add-tbl]").forEach((b) => {
        b.onclick = () => {
          const t = b.dataset.addTbl;
          if (state.db[t].length >= 200) { state.cellError = `${t}: max 200 editable rows`; render(); return; }
          state.cellError = null;
          state.db[t].push(t === "emp" ? [vText("eve"), vInt(1n)] : [vInt(2n), vText("qa")]);
          render();
        };
      });
      container.querySelectorAll("[data-null-tbl]").forEach((b) => {
        b.onclick = () => {
          const t = b.dataset.nullTbl;
          if (state.db[t].length >= 200) { state.cellError = `${t}: max 200 editable rows`; render(); return; }
          state.cellError = null;
          state.db[t].push(t === "emp" ? [vText("nil"), null] : [null, vText("unk")]);
          render();
        };
      });
      const sqlInput = container.querySelector("#sql-input");
      sqlInput.oninput = () => {
        state.sql = sqlInput.value;
        if (sqlDebounce !== null) clearTimeout(sqlDebounce);
        sqlDebounce = setTimeout(() => {
          sqlDebounce = null;
          const start = sqlInput.selectionStart, end = sqlInput.selectionEnd;
          render();
          const next = container.querySelector("#sql-input");
          if (next && !container.hidden) { next.focus(); next.setSelectionRange(start, end); }
        }, 260);
      };
      container.querySelectorAll("[data-q]").forEach((b) => {
        b.onclick = () => { state.sql = b.dataset.q; render(); };
      });
      const simpBtn = container.querySelector("#sql-apply-simp");
      if (simpBtn && simplifiedSql) {
        simpBtn.onclick = () => { state.sql = simplifiedSql; render(); };
      }
      const copyBtn = container.querySelector("#sql-copy-lean");
      if (copyBtn) {
        copyBtn.onclick = () => {
          const txt = parsed ? buildLeanEvalSnippet(schema, state.db, state.sql, parsed) : snippets.sql;
          copyText(copyBtn, txt, "Copied Lean snippet!");
        };
      }
      const ruleSel = container.querySelector("#sql-rule-select");
      ruleSel.onchange = () => { state.selectedRuleId = ruleSel.value; render(); };
      container.querySelector("#sql-try-before").onclick = () => { state.sql = rule.beforeSql; render(); };
      container.querySelector("#sql-try-after").onclick = () => { state.sql = rule.afterSql; render(); };
      const loadCex = container.querySelector("#sql-load-cex");
      if (loadCex && state.lastCex) {
        loadCex.onclick = () => {
          state.db = {
            emp: state.lastCex.emp.map((r) => r.slice()),
            dept: state.lastCex.dept.map((r) => r.slice()),
          };
          state.sql = rule.beforeSql;
          render();
        };
      }
    }

    return {
      render,
      selectPreset(id) {
        if (id && PRESETS.some((p) => p.id === id)) {
          const p = PRESETS.find((x) => x.id === id);
          state.presetId = p.id;
          state.db = p.db();
          state.sql = p.sql;
          state.blurb = p.blurb;
        }
        render();
      },
      presets: PRESETS,
    };
  }

  const exported = {
    TRUTH_VALUES, truthRank, truthAnd, truthOr, truthNot, truthOfBool, truthIsTrue,
    vInt, vText, vBool, truthToDatum, hasType, datumEq, rowEq, formatDatum,
    datumToTruth, evalCmp, evalArith, evalUnOp, evalBinOp, datumInList, CMP_NEGATE, CMP_SWAP,
    E, Q, evalExpr, evalTruth, tracePredicate,
    exprTypeOf, exprDivSafe, exprIsSafe, exprIsSafePredicate,
    exprSubst, exprLowerLeft, exprLowerRight, simplifyExpr,
    MAX_SANDBOX_ROWS, MAX_RENDER_ROWS,
    queryArity, queryTypeOf, dbConforms, listDedup, evalQuery, evalQueryWithTrace,
    inspectEquijoin, relAt, simplifyQuery, parseSQL, formatQuery, formatExpr,
    findCounterexample, DEFAULT_SCHEMA, defaultDb, REWRITE_RULES, PRESETS,
    buildLeanEvalSnippet, mount,
  };

  if (typeof module !== "undefined" && module.exports) module.exports = exported;
  root.PlaygroundSQL = exported;
})(typeof globalThis !== "undefined" ? globalThis : this);
