// Cryptographic Standards explorer: filter by standards body (IETF/IRTF-CFRG, NIST, C2SP),
// toggle assurance badges (Test Vectors, Security Proof, Asymptotic PPT, UC, QROM), search by
// RFC/FIPS/primitive/module/declaration/assumption, and inspect verified Lean statements & links.
"use strict";
(() => {
  const { data, meta, int, esc, highlightLean } = V;
  V.header("Standards");

  const SP = data.standards || {};
  const ITEMS = SP.standards || [];
  const BODIES = SP.bodies || [];
  const BADGE_DEFS = SP.badges || [];
  const SCORECARD = SP.scorecard || null;
  const SC_CHECKS = (SCORECARD && SCORECARD.checks) || [];
  const SC_SLUGS = new Set(SC_CHECKS.map((c) => c.slug));
  const ASSUMPTIONS = SP.assumptions || [];
  const DECL_SIGS = SP.decl_sigs || {};
  const PLAYGROUNDS = SP.playgrounds || {};
  const REVIEW_GUIDES = SP.review_guides || {};
  const DEFAULT_GUIDE = SP.review_guide || [];
  const COUNTS = SP.counts || { total: ITEMS.length, by_body: {}, by_badge: {} };
  const FORMALIZED_BADGES = COUNTS.formalized_by_badge || COUNTS.by_badge || {};
  const FORMALIZED_COUNT = COUNTS.formalized != null
    ? COUNTS.formalized
    : ITEMS.filter((s) => !s.foundations_only).length;
  const FOUNDATIONS_COUNT = COUNTS.foundations_only != null
    ? COUNTS.foundations_only
    : ITEMS.length - FORMALIZED_COUNT;

  const byId = new Map(ITEMS.map((s, i) => [s.id, i]));
  const bodyByKey = new Map(BODIES.map((b) => [b.key, b]));
  const badgeMeta = new Map(BADGE_DEFS.map(([slug, label, icon, cls, desc]) => [
    label, { slug, label, icon, cls, desc },
  ]));
  const badgeBySlug = new Map(BADGE_DEFS.map(([slug, label]) => [slug, label]));

  const BODY_COLOR = {
    "ietf-cfrg": "var(--s1)",
    "nist": "var(--s3)",
    "c2sp": "var(--s7)",
  };
  const ASS_STYLE = {
    standard: ["tb-info", "std"],
    novel: ["tb-warn", "novel"],
    vocabulary: ["tb-muted", "vocab"],
  };

  function safeExternalUrl(url) {
    return /^https?:\/\//i.test(url || "") ? url : "";
  }

  function bodyDot(bodyKey) {
    const col = BODY_COLOR[bodyKey] || "var(--other)";
    return `<span class="key" style="background:${col}"></span>`;
  }

  function renderBadge(label, small = false) {
    const bm = badgeMeta.get(label) || { icon: "·", cls: "tb-muted", desc: "" };
    return `<span class="tbadge ${esc(bm.cls)}${small ? " tbadge-sm" : ""}"` +
      `${bm.desc ? ` data-tip="${esc(bm.desc)}"` : ""}>${esc(bm.icon)} ${esc(label)}</span>`;
  }

  function isPassingTrustStatus(st) {
    return st === "clean" || st === "ok";
  }

  function isFlaggedTrustStatus(st) {
    return st === "baselined" || st === "flagged" || st === "partial" || st === "missing" || st === "failed";
  }

  function normalizeTrustFilter(raw) {
    if (!raw || !SCORECARD) return "";
    if (raw === "all-clean" || raw === "flagged") return raw;
    if (raw.includes(":")) {
      const [slug, mode] = raw.split(":", 2);
      if (SC_SLUGS.has(slug) && (mode === "clean" || mode === "flagged")) {
        return `${slug}:${mode}`;
      }
      return "";
    }
    if (SC_SLUGS.has(raw)) {
      const hasFlagged = ITEMS.some((s) => s.trust && s.trust[raw] && isFlaggedTrustStatus(s.trust[raw].status));
      return `${raw}:${hasFlagged ? "flagged" : "clean"}`;
    }
    return "";
  }

  function matchesTrustFilter(s, filterVal) {
    if (!filterVal) return true;
    const tr = s.trust;
    if (!tr) return false;
    if (filterVal === "all-clean") return Boolean(tr.all_clean);
    if (filterVal === "flagged") return (tr.flagged || 0) > 0;
    const [slug, mode] = filterVal.split(":", 2);
    const chk = tr[slug];
    if (!chk) return false;
    if (mode === "clean") return isPassingTrustStatus(chk.status);
    if (mode === "flagged") return isFlaggedTrustStatus(chk.status);
    return true;
  }

  function renderTrustSummaryPill(tr) {
    if (!tr || !tr.applicable) return "";
    const parts = SC_CHECKS.map((c) => {
      const st = tr[c.slug] ? tr[c.slug].status : "na";
      return `${c.short_label}: ${st}`;
    });
    const tip = parts.join(" · ");
    if (tr.all_clean) {
      return `<span class="tbadge tb-good tbadge-sm" data-tip="${esc(tip)}">✓ ${int(tr.passed)}/${int(tr.applicable)} trust</span>`;
    }
    if (tr.flagged > 0) {
      const isCrit = (tr.single_def && tr.single_def.status === "failed") ||
        (tr.import_all && tr.import_all.status === "flagged");
      return `<span class="tbadge ${isCrit ? "tb-crit" : "tb-warn"} tbadge-sm" data-tip="${esc(tip)}">⚑ ${int(tr.passed)}/${int(tr.applicable)} trust</span>`;
    }
    return `<span class="tbadge tb-muted tbadge-sm" data-tip="${esc(tip)}">${int(tr.passed)}/${int(tr.applicable)} trust</span>`;
  }

  function formatShortPath(rel) {
    return String(rel || "")
      .replace(/^CslibFrontier\//, "")
      .replace(/^CslibFrontierTests\//, "Tests/");
  }

  function renderDetailTrustSection(s) {
    const tr = s.trust;
    if (!tr) return "";
    const rows = [];

    // 1. Baseline Gaps
    const g = tr.gaps || {};
    let gBadgeCls = "tb-muted";
    let gBadgeTxt = "Unavailable";
    let gMetric = "Repository baseline files were not present in this build.";
    if (g.status === "clean") {
      gBadgeCls = "tb-good";
      gBadgeTxt = "Clean";
      gMetric = "0 reduction · 0 premise · 0 assumption gaps";
    } else if (g.status === "baselined") {
      gBadgeCls = "tb-warn";
      gBadgeTxt = `${int(g.total || 0)} baselined`;
      gMetric = `${int(g.reduction_gaps || 0)} reduction · ${int(g.premise_gaps || 0)} premise · ${int(g.assumption_gaps || 0)} assumption gaps`;
    }
    if (g.available && ((g.reduction_via || 0) > 0 || (g.reduction_exempt || 0) > 0)) {
      const notes = [];
      if (g.reduction_via) notes.push(`${int(g.reduction_via)} via certified program`);
      if (g.reduction_exempt) notes.push(`${int(g.reduction_exempt)} exempt`);
      gMetric += ` (${notes.join(", ")})`;
    }
    let gDetail = "";
    if (g.items && g.items.length) {
      const extra = (g.total || 0) > g.items.length
        ? ` (showing ${int(g.items.length)} of ${int(g.total)})`
        : "";
      gDetail = `<details class="std-trust-details" open><summary>Baselined items (${int(g.items.length)})${extra}</summary><ul class="std-trust-items">` +
        g.items.map((it) => {
          const link = it.file
            ? ` <a class="src-ln" href="${esc(V.source(it.file))}">${esc(formatShortPath(it.file))}</a>`
            : "";
          return `<li><span class="tbadge tb-warn tbadge-sm">${esc(it.kind)}</span> <code>${esc(it.name)}</code>${link}` +
            (it.reason ? `<div class="small muted">${esc(it.reason)}</div>` : "") + `</li>`;
        }).join("") + `</ul></details>`;
    }
    rows.push({ label: "Baseline Gaps", cls: gBadgeCls, badge: gBadgeTxt, metric: gMetric, detail: gDetail });

    // 2. import all hygiene
    const ia = tr.import_all || {};
    const iaFilesTotal = ia.files_total != null ? ia.files_total : (ia.files || []).length;
    let iaBadgeCls = "tb-muted";
    let iaBadgeTxt = "N/A";
    let iaMetric = "No linked Lean files to scan.";
    if (ia.status === "clean") {
      iaBadgeCls = "tb-good";
      iaBadgeTxt = "Clean";
      iaMetric = `0 occurrences across ${int(ia.files_checked || 0)} Lean files`;
    } else if (ia.status === "flagged") {
      iaBadgeCls = "tb-crit";
      iaBadgeTxt = `${int(ia.count || 0)} flagged`;
      iaMetric = `${int(ia.count || 0)} occurrence${ia.count === 1 ? "" : "s"} in ${int(iaFilesTotal)} of ${int(ia.files_checked || 0)} Lean files`;
    }
    let iaDetail = "";
    if (ia.files && ia.files.length) {
      const iaExtra = iaFilesTotal > ia.files.length
        ? ` (showing ${int(ia.files.length)} of ${int(iaFilesTotal)})`
        : "";
      iaDetail = `<details class="std-trust-details" open><summary>Flagged files (${int(ia.files.length)})${iaExtra}</summary><ul class="std-trust-items">` +
        ia.files.map((f) => {
          const lnLinks = (f.lines || []).map((ln) =>
            `<a class="src-ln" href="${esc(V.source(f.path, ln))}">#L${int(ln)}</a>`
          ).join(" ");
          return `<li><code>${esc(formatShortPath(f.path))}</code> ${lnLinks}</li>`;
        }).join("") + `</ul></details>`;
    }
    rows.push({ label: "import all", cls: iaBadgeCls, badge: iaBadgeTxt, metric: iaMetric, detail: iaDetail });

    // 3. Canonical Game Spelling
    const gs = tr.game_spelling || {};
    let gsBadgeCls = "tb-muted";
    let gsBadgeTxt = gs.status === "unavailable" ? "Unavailable" : "N/A";
    let gsMetric = gs.status === "unavailable"
      ? "Game-spelling checker unavailable."
      : "No CslibFrontier/Crypto/ modules linked.";
    if (gs.status === "clean") {
      gsBadgeCls = "tb-good";
      gsBadgeTxt = "Clean";
      gsMetric = `${int(gs.files_checked || 0)} Crypto files · 0 active` +
        (gs.exempt ? ` · ${int(gs.exempt)} exempt` : "");
    } else if (gs.status === "flagged") {
      gsBadgeCls = "tb-warn";
      gsBadgeTxt = `${int(gs.active || 0)} active`;
      const ruleBits = Object.entries(gs.by_rule || {}).map(([r, n]) => `${r}: ${int(n)}`);
      gsMetric = `${int(gs.files_checked || 0)} Crypto files · ${ruleBits.join(", ")}` +
        (gs.exempt ? ` · ${int(gs.exempt)} exempt` : "");
    }
    let gsDetail = "";
    if (gs.findings && gs.findings.length) {
      const extra = (gs.active || 0) > gs.findings.length
        ? ` (showing ${int(gs.findings.length)} of ${int(gs.active)})`
        : "";
      gsDetail = `<details class="std-trust-details"><summary>Active game-spelling findings (${int(gs.findings.length)})${extra}</summary><ul class="std-trust-items">` +
        gs.findings.map((f) =>
          `<li><span class="tbadge tb-warn tbadge-sm">${esc(f.rule)}</span> ` +
          `<code>${esc(f.decl)}</code> ` +
          `<a class="src-ln" href="${esc(V.source(f.file, f.line || undefined))}">${esc(formatShortPath(f.file))}${f.line ? `#L${int(f.line)}` : ""}</a></li>`
        ).join("") + `</ul></details>`;
    }
    rows.push({ label: "Game Spelling", cls: gsBadgeCls, badge: gsBadgeTxt, metric: gsMetric, detail: gsDetail });

    // 4. Negative Witnesses
    const nw = tr.negative_witnesses || {};
    let nwBadgeCls = "tb-muted";
    let nwBadgeTxt = nw.status === "unavailable" ? "Unavailable" : "N/A";
    let nwMetric = nw.status === "unavailable"
      ? "Negative-witness checker unavailable."
      : "No public security game definitions in linked Crypto modules.";
    if (nw.status === "clean" || nw.status === "partial" || nw.status === "missing") {
      const covered = (nw.witnessed || 0) + (nw.exempt || 0);
      if (nw.status === "clean") {
        nwBadgeCls = "tb-good";
        nwBadgeTxt = `Clean (${int(covered)}/${int(nw.games_checked || 0)})`;
      } else if (nw.status === "partial") {
        nwBadgeCls = "tb-warn";
        nwBadgeTxt = `Partial (${int(covered)}/${int(nw.games_checked || 0)})`;
      } else {
        nwBadgeCls = "tb-warn";
        nwBadgeTxt = `Missing (0/${int(nw.games_checked || 0)})`;
      }
      const kindBits = Object.entries(nw.by_kind || {}).map(([k, n]) => `${k}: ${int(n)}`);
      nwMetric = `${int(nw.witnessed || 0)} witnessed · ${int(nw.exempt || 0)} exempt · ${int(nw.missing || 0)} missing (${int(nw.games_checked || 0)} games)` +
        (kindBits.length ? ` · ${kindBits.join(", ")}` : "");
    }
    let nwDetail = "";
    if (nw.missing_games && nw.missing_games.length) {
      const extra = (nw.missing || 0) > nw.missing_games.length
        ? ` (showing ${int(nw.missing_games.length)} of ${int(nw.missing)})`
        : "";
      nwDetail = `<details class="std-trust-details"><summary>Unwitnessed games (${int(nw.missing_games.length)})${extra}</summary><ul class="std-trust-items">` +
        nw.missing_games.map((mg) =>
          `<li><code>${esc(mg.decl)}</code> ` +
          `<a class="src-ln" href="${esc(V.source(mg.file, mg.line || undefined))}">${esc(formatShortPath(mg.file))}${mg.line ? `#L${int(mg.line)}` : ""}</a></li>`
        ).join("") + `</ul></details>`;
    }
    rows.push({ label: "Negative Witnesses", cls: nwBadgeCls, badge: nwBadgeTxt, metric: nwMetric, detail: nwDetail });

    // 5. Single-Def Correspondence
    const sd = tr.single_def || {};
    const sdViolTotal = sd.violations_total != null ? sd.violations_total : (sd.violations || []).length;
    let sdBadgeCls = "tb-muted";
    let sdBadgeTxt = sd.status === "unavailable" ? "Unavailable" : (sd.status === "skipped" ? "Skipped" : "N/A");
    let sdMetricHtml = esc(
      sd.status === "unavailable"
        ? "Single-definition vector checker unavailable."
        : "Not matched by single-definition catalog audit."
    );
    if (sd.status === "ok" || sd.status === "baselined" || sd.status === "failed") {
      if (sd.status === "ok") {
        sdBadgeCls = "tb-good";
        sdBadgeTxt = "Verified";
      } else if (sd.status === "baselined") {
        sdBadgeCls = "tb-warn";
        sdBadgeTxt = "Baselined";
      } else {
        sdBadgeCls = "tb-crit";
        sdBadgeTxt = "Failed";
      }
      const bits = [];
      if ((sd.verified_vectors || 0) > 0) {
        bits.push(`${int(sd.verified_vectors)} verified vector${sd.verified_vectors === 1 ? "" : "s"}`);
      } else if (sd.status === "ok") {
        bits.push("Linked modules & declarations resolved");
      }
      const modePills = (sd.verification_modes || []).map((m) =>
        `<span class="tbadge tb-info tbadge-sm">${esc(m === "guard" ? "#guard" : m)}</span>`
      ).join(" ");
      if (modePills) bits.push(modePills);
      if (sd.spec_constant) {
        bits.push(`Spec: <code>${esc(sd.spec_constant)}</code>`);
      }
      if (!bits.length) {
        bits.push(`${int(sdViolTotal)} violation${sdViolTotal === 1 ? "" : "s"}`);
      }
      sdMetricHtml = bits.join(" · ");
    }
    let sdDetail = "";
    if (sd.violations && sd.violations.length) {
      const catHref = V.source(s.source_path, s.line || undefined);
      const sdExtra = sdViolTotal > sd.violations.length
        ? ` (showing ${int(sd.violations.length)} of ${int(sdViolTotal)})`
        : "";
      sdDetail = `<details class="std-trust-details" open><summary>Violations (${int(sd.violations.length)})${sdExtra}</summary><ul class="std-trust-items">` +
        sd.violations.map((v) =>
          `<li><span class="tbadge tb-crit tbadge-sm">${esc(v.code)}</span> ${esc(v.detail)} ` +
          `<a class="src-ln" href="${esc(catHref)}">${esc(s.source_path.replace(/^results\//, ""))}#L${int(s.line)}</a></li>`
        ).join("") + `</ul></details>`;
    }
    rows.push({
      label: "Single-Def Vectors",
      cls: sdBadgeCls,
      badge: sdBadgeTxt,
      metricHtml: sdMetricHtml,
      detail: sdDetail,
    });

    const summaryLabel = tr.applicable
      ? ` (${int(tr.passed)}/${int(tr.applicable)} passing)`
      : "";
    return `<div class="section-title">Crypto trust &amp; spelling scorecard${summaryLabel}</div>` +
      `<div class="std-trust-panel">` +
      rows.map((r) =>
        `<div class="std-trust-row">` +
        `<div class="std-trust-head"><span class="std-trust-label">${esc(r.label)}</span>` +
        `<span class="tbadge ${esc(r.cls)} tbadge-sm">${esc(r.badge)}</span></div>` +
        `<div class="small muted std-trust-metric">${r.metricHtml != null ? r.metricHtml : esc(r.metric)}</div>` +
        `${r.detail || ""}</div>`
      ).join("") + `</div>`;
  }

  // Precompute rich search haystack per standard.
  const haystacks = ITEMS.map((s) => {
    const declText = (s.decls || []).map((d) => `${d[0]} ${d[2] || ""}`).join(" ");
    const assText = (s.assumptions || []).map((ai) => {
      const a = ASSUMPTIONS[ai];
      return a ? `${a.name} ${a.full} ${a.status}` : "";
    }).join(" ");
    const resText = (s.results || []).map(([id, t]) => `${id} ${t}`).join(" ");
    const tr = s.trust || {};
    const trustTokens = [];
    if (tr.game_spelling && tr.game_spelling.by_rule) {
      trustTokens.push(...Object.keys(tr.game_spelling.by_rule));
    }
    if (tr.single_def && tr.single_def.violations) {
      trustTokens.push(...tr.single_def.violations.map((v) => v.code || ""));
    }
    return [
      s.spec_id, s.title, s.body, s.body_label, s.primitive, s.coverage,
      (s.modules || []).join(" "), declText, (s.tests || []).join(" "),
      s.tests_note, s.security, s.assumptions_text, assText, resText,
      (s.badges || []).join(" "), trustTokens.join(" "),
    ].join(" ").toLowerCase();
  });

  // ---- Summary KPI tiles --------------------------------------------------------------------
  const tilesEl = document.getElementById("tiles");
  if (tilesEl) {
    const byBody = COUNTS.by_body || {};
    const tileSpecs = [
      {
        label: "Formalized standards",
        value: FORMALIZED_COUNT,
        note: FOUNDATIONS_COUNT
          ? `+ ${int(FOUNDATIONS_COUNT)} foundations-only · synced from results/standards-*.md`
          : `${BODIES.length} standards bodies synced from results/standards-*.md`,
        action: () => { state.body = ""; state.badge = ""; state.trust = ""; syncControls(); render(true); },
      },
      ...BODIES.map((b) => ({
        label: b.label,
        value: byBody[b.key] || b.count || 0,
        note: b.foundations_only && b.foundations_only === b.count
          ? `${b.path} (foundations only)`
          : b.path,
        dot: BODY_COLOR[b.key],
        action: () => { state.body = state.body === b.key ? "" : b.key; syncControls(); render(true); },
      })),
      {
        label: "With test vectors",
        value: FORMALIZED_BADGES["Test Vectors"] || 0,
        note: "official NIST / RFC / Round-3 KAT checks",
        action: () => { state.badge = state.badge === "Test Vectors" ? "" : "Test Vectors"; syncControls(); render(true); },
      },
      {
        label: "With security proofs",
        value: FORMALIZED_BADGES["Security Proof"] || 0,
        note: `${int(FORMALIZED_BADGES["Asymptotic PPT"] || 0)} asymptotic PPT · ${int(FORMALIZED_BADGES["UC"] || 0)} UC`,
        action: () => { state.badge = state.badge === "Security Proof" ? "" : "Security Proof"; syncControls(); render(true); },
      },
    ];
    tilesEl.innerHTML = tileSpecs.map((t, idx) =>
      `<button type="button" class="card tile tile-link std-tile" data-tile="${idx}">` +
      `<div class="label"><span>${t.dot ? `<span class="key" style="background:${t.dot}"></span>` : ""}${esc(t.label)}</span>` +
      `<span class="tile-go" aria-hidden="true">→</span></div>` +
      `<div class="value num">${int(t.value)}</div>` +
      `<div class="note">${esc(t.note)}</div></button>`
    ).join("");
    tilesEl.querySelectorAll("button[data-tile]").forEach((btn) => {
      btn.onclick = () => tileSpecs[+btn.dataset.tile].action();
    });
  }

  // ---- Controls & state ---------------------------------------------------------------------
  const state = { q: "", body: "", badge: "", trust: "", sort: "catalog", sel: null };
  const scorecardEl = document.getElementById("trust-scorecard");
  const qEl = document.getElementById("q");
  const sortEl = document.getElementById("sort");
  const bodiesEl = document.getElementById("bodies");
  const badgesEl = document.getElementById("badges");
  const countEl = document.getElementById("count");
  const listEl = document.getElementById("list");
  const detailEl = document.getElementById("detail");
  const guideEl = document.getElementById("review-guide");

  // ---- Live Crypto Trust & Spelling Scorecard panel -----------------------------------------
  if (scorecardEl && SCORECARD && SC_CHECKS.length) {
    const fSum = (SCORECARD.summary && SCORECARD.summary.formalized) ||
      (SCORECARD.summary && SCORECARD.summary.all) || { total: FORMALIZED_COUNT, all_clean: 0, with_findings: 0, by_check: {} };
    const allSum = (SCORECARD.summary && SCORECARD.summary.all) || fSum;
    const rb = SCORECARD.repo_baselines || {};
    const haTotal = (rb.hardness_assumptions_docstrings || 0) +
      (rb.hardness_assumptions_locators || 0) +
      (rb.hardness_assumptions_headlines || 0);
    const scopeNote = FOUNDATIONS_COUNT
      ? " Card totals track formalized standards; filter pills include foundations-only entries."
      : "";
    const baselineSub = (rb.available
      ? `Repo baselines: ${int(rb.reduction_witnesses_gaps || 0)} reduction gaps ` +
        `(${int(rb.reduction_witnesses_via || 0)} via certified, ${int(rb.reduction_witnesses_exempt || 0)} exempt) · ` +
        `${int(rb.security_premises || 0)} security premises · ${int(haTotal)} hardness-assumption gaps.`
      : "Repository baseline JSON files not loaded in this build.") + scopeNote;

    const cardsHtml = SC_CHECKS.map((chk) => {
      const slug = chk.slug;
      const fb = (fSum.by_check && fSum.by_check[slug]) || {};
      const ab = (allSum.by_check && allSum.by_check[slug]) || fb;
      const fApp = fb.applicable || 0;
      const fPass = slug === "single_def" ? (fb.ok || 0) : (fb.clean || 0);
      const fFlag = Math.max(0, fApp - fPass);
      const allApp = ab.applicable || 0;
      const allPass = slug === "single_def" ? (ab.ok || 0) : (ab.clean || 0);
      const allFlag = Math.max(0, allApp - allPass);

      let badgeCls = "tb-muted";
      let badgeLbl = fb.unavailable ? "Unavailable" : "N/A";
      if (fApp > 0) {
        if (fFlag === 0) {
          badgeCls = "tb-good";
          badgeLbl = slug === "single_def" ? "Verified" : "Clean";
        } else if (slug === "single_def") {
          if ((fb.failed || 0) > 0) {
            badgeCls = "tb-crit";
            badgeLbl = `${int(fb.failed)} failed`;
          } else {
            badgeCls = "tb-warn";
            badgeLbl = `${int(fb.baselined || fFlag)} baselined`;
          }
        } else if (slug === "import_all") {
          badgeCls = "tb-crit";
          badgeLbl = `${int(fFlag)} flagged`;
        } else {
          badgeCls = "tb-warn";
          badgeLbl = slug === "gaps" ? `${int(fFlag)} baselined` : `${int(fFlag)} flagged`;
        }
      }

      let note = "";
      if (slug === "gaps") {
        note = rb.available ? `${int(fb.baselined || 0)} baselined · formalized` : "baselines unavailable";
      } else if (slug === "import_all") {
        note = `${int(fb.flagged || 0)} flagged · formalized`;
      } else if (slug === "game_spelling") {
        note = `${int(fb.flagged || 0)} with active findings · formalized`;
      } else if (slug === "negative_witnesses") {
        note = `${int(fb.partial || 0)} partial · ${int(fb.missing || 0)} missing · ${int(fb.na || 0)} N/A · formalized`;
      } else if (slug === "single_def") {
        note = `${int(fb.failed || 0)} failed · ${int(fb.baselined || 0)} baselined · formalized`;
      }

      const primaryTarget = fApp > 0
        ? (fFlag > 0 ? `${slug}:flagged` : `${slug}:clean`)
        : (allFlag > 0 ? `${slug}:flagged` : `${slug}:clean`);
      const metricText = fApp > 0 ? `${int(fPass)} / ${int(fApp)}` : "—";
      return `<div class="std-sc-card" data-sc-slug="${esc(slug)}">` +
        `<button type="button" class="std-sc-main" data-trust="${esc(primaryTarget)}" aria-pressed="false" data-tip="${esc(chk.description || "")}"${allApp ? "" : " disabled"}>` +
        `<div class="std-sc-top"><span class="std-sc-name">${esc(chk.label)}</span>` +
        `<span class="tbadge ${esc(badgeCls)} tbadge-sm">${esc(badgeLbl)}</span></div>` +
        `<div class="std-sc-val num">${metricText}</div>` +
        `<div class="std-sc-note">${esc(note)}</div></button>` +
        `<div class="std-sc-pills" role="group" aria-label="${esc(chk.label)} filter (all catalog entries)">` +
        `<button type="button" class="std-sc-pill" data-trust="${esc(slug)}:clean" aria-pressed="false" data-tip="Filter all catalog standards passing ${esc(chk.label)}"${allPass ? "" : " disabled"}>Pass <span class="num">${int(allPass)}</span></button>` +
        `<button type="button" class="std-sc-pill" data-trust="${esc(slug)}:flagged" aria-pressed="false" data-tip="Filter all catalog standards flagged on ${esc(chk.label)}"${allFlag ? "" : " disabled"}>Flagged <span class="num">${int(allFlag)}</span></button>` +
        `</div></div>`;
    }).join("");

    scorecardEl.innerHTML =
      `<div class="std-sc-head">` +
      `<div><div class="std-sc-title-row"><h2>Crypto trust &amp; spelling scorecard</h2>` +
      `<span class="tbadge ${fSum.with_findings ? "tb-info" : "tb-good"} tbadge-sm num">${int(fSum.all_clean || 0)} / ${int(fSum.total || FORMALIZED_COUNT)} formalized all-clean</span></div>` +
      `<div class="small muted">${esc(baselineSub)}</div></div>` +
      `<div class="std-sc-actions" role="group" aria-label="Quick trust filters">` +
      `<button type="button" class="chip" data-trust="all-clean" aria-pressed="false">✓ All clean <span class="muted num" style="margin-left:4px">${int(allSum.all_clean || 0)}</span></button>` +
      `<button type="button" class="chip" data-trust="flagged" aria-pressed="false">⚑ Flagged <span class="muted num" style="margin-left:4px">${int(allSum.with_findings || 0)}</span></button>` +
      `</div></div>` +
      `<div class="std-sc-grid">${cardsHtml}</div>`;
    scorecardEl.hidden = false;

    scorecardEl.querySelectorAll("button[data-trust]").forEach((btn) => {
      btn.onclick = () => {
        const val = btn.dataset.trust || "";
        state.trust = state.trust === val ? "" : val;
        syncControls();
        render(true);
      };
    });
  }

  const sortOpts = [
    ["catalog", "Catalog order"],
    ["spec", "Standard ID (A–Z)"],
    ["badges", "Most assurance badges"],
    ["trust", "Most trust checks passing"],
    ["modules", "Most Lean modules"],
    ["results", "Most registered results"],
  ];
  sortEl.innerHTML = sortOpts.map(([v, l]) => `<option value="${v}">${esc(l)}</option>`).join("");

  if (bodiesEl) {
    const allChip = `<button type="button" class="chip" data-body="" aria-pressed="true">` +
      `All bodies <span class="muted num" style="margin-left:4px">${int(ITEMS.length)}</span></button>`;
    const bodyChips = BODIES.map((b) =>
      `<button type="button" class="chip" data-body="${esc(b.key)}" aria-pressed="false" data-tip="${esc(b.description || "")}">` +
      `${bodyDot(b.key)}${esc(b.label)} <span class="muted num" style="margin-left:4px">${int(b.count || 0)}</span></button>`
    ).join("");
    bodiesEl.innerHTML = allChip + bodyChips;
    bodiesEl.querySelectorAll("button[data-body]").forEach((btn) => {
      btn.onclick = () => {
        const key = btn.dataset.body;
        state.body = state.body === key ? "" : key;
        syncControls();
        render(true);
      };
    });
  }

  if (badgesEl) {
    const byBadge = COUNTS.by_badge || {};
    const active = BADGE_DEFS.filter(([, label]) => (byBadge[label] || 0) > 0);
    badgesEl.innerHTML = active.map(([slug, label, icon, , desc]) =>
      `<button type="button" class="chip" data-badge="${esc(label)}" data-slug="${esc(slug)}" aria-pressed="false" data-tip="${esc(desc)}">` +
      `${esc(icon)} ${esc(label)} <span class="muted num" style="margin-left:4px">${int(byBadge[label] || 0)}</span></button>`
    ).join("");
    badgesEl.querySelectorAll("button[data-badge]").forEach((btn) => {
      btn.onclick = () => {
        const lbl = btn.dataset.badge;
        state.badge = state.badge === lbl ? "" : lbl;
        syncControls();
        render(true);
      };
    });
  }

  function syncControls() {
    if (bodiesEl) {
      bodiesEl.querySelectorAll("button[data-body]").forEach((btn) => {
        btn.setAttribute("aria-pressed", String(btn.dataset.body === state.body));
      });
    }
    if (badgesEl) {
      badgesEl.querySelectorAll("button[data-badge]").forEach((btn) => {
        btn.setAttribute("aria-pressed", String(btn.dataset.badge === state.badge));
      });
    }
    if (scorecardEl) {
      scorecardEl.querySelectorAll("button[data-trust]").forEach((btn) => {
        btn.setAttribute("aria-pressed", String(btn.dataset.trust === state.trust));
      });
      const activeSlug = state.trust && state.trust.includes(":") ? state.trust.split(":", 1)[0] : "";
      scorecardEl.querySelectorAll(".std-sc-card[data-sc-slug]").forEach((card) => {
        card.classList.toggle("is-active", card.dataset.scSlug === activeSlug);
      });
    }
    sortEl.value = state.sort;
  }

  function pushHash() {
    const bMeta = state.badge ? badgeMeta.get(state.badge) : null;
    V.setHash({
      s: state.sel != null && ITEMS[state.sel] ? ITEMS[state.sel].id : "",
      body: state.body,
      badge: bMeta ? bMeta.slug : state.badge,
      trust: state.trust,
      q: state.q,
      sort: state.sort === "catalog" ? "" : state.sort,
    });
  }

  qEl.oninput = () => { state.q = qEl.value.trim().toLowerCase(); render(true); };
  sortEl.onchange = () => { state.sort = sortEl.value; render(true); };

  function matches(i) {
    const s = ITEMS[i];
    if (state.body && s.body !== state.body) return false;
    if (state.badge && !(s.badges || []).includes(state.badge)) return false;
    if (state.trust && !matchesTrustFilter(s, state.trust)) return false;
    if (!state.q) return true;
    const hay = haystacks[i];
    return state.q.split(/\s+/).every((tok) => hay.includes(tok));
  }

  function render(updateUrl = false) {
    const idx = [];
    for (let i = 0; i < ITEMS.length; i++) if (matches(i)) idx.push(i);
    const cmp = {
      catalog: (a, b) => a - b,
      spec: (a, b) => ITEMS[a].spec_id.localeCompare(ITEMS[b].spec_id) || a - b,
      badges: (a, b) => (ITEMS[b].badges || []).length - (ITEMS[a].badges || []).length || a - b,
      trust: (a, b) => {
        const ta = ITEMS[a].trust || {};
        const tb = ITEMS[b].trust || {};
        const ra = ta.applicable ? (ta.passed || 0) / ta.applicable : -1;
        const rb = tb.applicable ? (tb.passed || 0) / tb.applicable : -1;
        return rb - ra || (tb.passed || 0) - (ta.passed || 0) || a - b;
      },
      modules: (a, b) => (ITEMS[b].modules || []).length - (ITEMS[a].modules || []).length || a - b,
      results: (a, b) => (ITEMS[b].results || []).length - (ITEMS[a].results || []).length || a - b,
    }[state.sort] || ((a, b) => a - b);
    idx.sort(cmp);

    const hasFilter = Boolean(state.q || state.body || state.badge || state.trust);
    const resetBtn = hasFilter
      ? ` · <button type="button" class="bk-clear-btn" id="reset-filters">Reset filters</button>`
      : "";
    countEl.innerHTML = `${int(idx.length)} of ${int(ITEMS.length)} standards` + resetBtn;
    const rb = document.getElementById("reset-filters");
    if (rb) {
      rb.onclick = () => {
        state.q = ""; qEl.value = "";
        state.body = "";
        state.badge = "";
        state.trust = "";
        syncControls();
        render(true);
      };
    }

    if (!idx.length) {
      listEl.innerHTML = `<p class="empty" style="padding:14px">No standards match the current filters.</p>`;
    } else {
      const activeBodyMeta = state.body ? bodyByKey.get(state.body) : null;
      const bodyBanner = activeBodyMeta && activeBodyMeta.note
        ? `<div class="std-note" role="note">${esc(activeBodyMeta.note)}</div>`
        : "";
      listEl.innerHTML = bodyBanner +
        `<table><thead><tr><th scope="col">Standard &amp; primitive</th><th scope="col" class="r">Modules</th></tr></thead><tbody>` +
        idx.map((i) => {
          const s = ITEMS[i];
          const allBadges = s.badges || [];
          const overflow = allBadges.length > 5
            ? `<span class="tbadge tb-muted tbadge-sm" data-tip="${esc(allBadges.slice(5).join(", "))}">+${int(allBadges.length - 5)}</span>`
            : "";
          const bHtml = allBadges.slice(0, 5).map((b) => renderBadge(b, true)).join("") + overflow;
          const trustPill = renderTrustSummaryPill(s.trust);
          const bodyInfo = bodyByKey.get(s.body);
          const bodyShort = bodyInfo ? (bodyInfo.short_label || bodyInfo.label) : s.body_label;
          return `<tr data-i="${i}" aria-selected="${state.sel === i}">` +
            `<td><div><b>${esc(s.spec_id)}</b> · <span class="small">${esc(s.primitive)}</span></div>` +
            `<div class="small muted" style="margin-top:1px">${esc(s.title)}</div>` +
            `<div class="res-row-badges"><span class="tag">${bodyDot(s.body)}${esc(bodyShort)}</span>${bHtml}${trustPill}</div></td>` +
            `<td class="r num">${int((s.modules || []).length)}</td></tr>`;
        }).join("") + `</tbody></table>`;
      listEl.querySelectorAll("tbody tr").forEach((tr) => {
        tr.onclick = () => select(+tr.dataset.i, true);
      });
    }
    renderReviewGuide();
    if (updateUrl) pushHash();
  }

  function select(i, updateUrl = true) {
    state.sel = i;
    const s = ITEMS[i];
    if (!s) return;

    let html = `<div class="tag">${bodyDot(s.body)}${esc(s.body_label)} · ${esc(s.primitive)}</div>`;
    html += `<h2 style="margin:4px 0 6px">${esc(s.spec_id)}</h2>`;
    html += `<p class="small" style="margin:0 0 8px;max-width:78ch">${esc(s.title)}</p>`;
    if (s.coverage) {
      html += `<p class="small muted" style="margin:0 0 8px">Coverage: ${esc(s.coverage)}</p>`;
    }

    if (s.foundations_only) {
      const bMeta = bodyByKey.get(s.body);
      const noteMsg = (bMeta && bMeta.note)
        ? bMeta.note
        : "Foundations only: verified component primitives on main; standalone specification layer remains open.";
      html += `<div class="std-note" role="note"><b>Foundations only:</b> ${esc(noteMsg)}</div>`;
    }

    // 1. Assurance badges
    if (s.badges && s.badges.length) {
      html += `<div class="trust-row">${s.badges.map((b) => renderBadge(b)).join("")}</div>`;
    }

    // 2. Primary links: catalog line + external spec URLs + verified interactive playground links
    const links = [
      `<a href="${esc(V.source(s.source_path, s.line || undefined))}">Catalog: <code>${esc(s.source_path.replace(/^results\//, ""))}#L${int(s.line)}</code></a>`,
    ];
    (s.spec_urls || []).forEach((u, ui) => {
      const safe = safeExternalUrl(u);
      if (safe) {
        const lbl = (s.spec_urls.length > 1) ? `Spec ${ui + 1} ↗` : "Specification ↗";
        links.push(`<a href="${esc(safe)}" target="_blank" rel="noopener">${lbl}</a>`);
      }
    });
    const seenStdLabs = new Set();
    (s.modules || []).forEach((m) => {
      const shortM = m.replace(/^CslibFrontier\./, "");
      const pg = PLAYGROUNDS[shortM];
      if (pg && !seenStdLabs.has(pg[0])) {
        seenStdLabs.add(pg[0]);
        links.push(
          `<a href="${esc(V.siteUrl("playground/index.html#lab=" + encodeURIComponent(pg[0])))}">▶ Open in Playground (${esc(pg[1])})</a>`
        );
      }
    });
    html += `<div class="links">${links.join("")}</div>`;

    // 2b. Live Crypto Trust & Spelling Scorecard
    html += renderDetailTrustSection(s);

    // 3. Security Game & Reduction Theorem
    if (s.security) {
      html += `<div class="section-title">Security game &amp; reduction theorem</div>` +
        `<div class="stmt-card"><p class="small" style="margin:0;max-width:78ch">${esc(s.security)}</p></div>`;
    }

    // 4. Hardness Assumptions (cross-linked to assumptions.md)
    html += `<div class="section-title">Hardness assumptions</div>`;
    if (s.assumptions && s.assumptions.length) {
      html += `<ul class="cite-list">` + s.assumptions.map((ai) => {
        const a = ASSUMPTIONS[ai];
        if (!a) return "";
        const [cls] = ASS_STYLE[a.status] || ["tb-muted"];
        const invHref = V.source(a.file || "manual/programs-crypto-and-probability/assumptions.md", a.line || undefined);
        const assLinks = [`<a href="${esc(invHref)}">assumptions.md${a.line ? `#L${int(a.line)}` : ""}</a>`];
        if (a.nonvacuity_file) {
          const nvLbl = a.nonvacuity_decl
            ? `Non-vacuity: ${a.nonvacuity_decl}`
            : `Non-vacuity: ${a.nonvacuity_file.split("/").pop()}`;
          assLinks.push(`<a href="${esc(V.source(a.nonvacuity_file))}">${esc(nvLbl)}</a>`);
        }
        return `<li class="cite-item">` +
          `<div><code><b>${esc(a.name)}</b></code> <span class="tbadge ${cls} tbadge-sm">${esc(a.status)}</span></div>` +
          (a.source ? `<div class="small" style="margin-top:3px">${esc(a.source)}</div>` : "") +
          `<div class="cite-links">${assLinks.join("")}</div></li>`;
      }).join("") + `</ul>`;
      if (s.assumptions_text) {
        html += `<p class="small muted" style="margin:6px 0 0">${esc(s.assumptions_text)}</p>`;
      }
    } else {
      html += `<p class="small" style="margin:0">${esc(s.assumptions_text || "None")}</p>`;
    }

    // 5. Key Lean Declarations (statement-first signature cards with Module Explorer & copyable #check)
    if (s.decls && s.decls.length) {
      const renderStdDecl = ([raw, mod, full, line]) => {
        const fullName = full || raw;
        const shortM = mod ? mod.replace(/^CslibFrontier\./, "") : "";
        const modRel = mod ? mod.replace(/\./g, "/") + ".lean" : "";
        const sigEntry = mod ? DECL_SIGS[`${mod}:${fullName}`] : null;
        const sigLine = line || (sigEntry && sigEntry[0]) || 0;
        const sig = sigEntry ? sigEntry[1] : "";
        const doc = sigEntry && sigEntry.length > 2 ? sigEntry[2] : "";
        const pg = shortM ? PLAYGROUNDS[shortM] : null;
        const nameHtml = mod
          ? `<a class="stmt-name" href="${esc(V.apiDecl(mod, fullName))}"><code>${esc(raw)}</code></a>`
          : `<code class="stmt-name">${esc(raw)}</code>`;
        const acts = [
          mod ? `<a href="${esc(V.apiDecl(mod, fullName))}">API</a>` : "",
          shortM ? `<a href="modules.html#m=${encodeURIComponent(shortM)}">Module</a>` : "",
          modRel ? `<a href="${esc(V.source(modRel, sigLine || undefined))}">${sigLine ? `#L${int(sigLine)}` : "Source"}</a>` : "",
          pg ? `<a href="${esc(V.siteUrl("playground/index.html#lab=" + encodeURIComponent(pg[0])))}">Playground</a>` : "",
          mod ? `<button type="button" class="ed-copy-btn" data-copy-mod="${esc(mod)}" data-copy-decl="${esc(fullName)}" title="Copy Lean #check and #print axioms snippet">Copy #check</button>` : "",
        ].filter(Boolean).join("");
        if (sig) {
          return `<div class="stmt-card">` +
            `<div class="stmt-head">${nameHtml}<span class="stmt-actions">${acts}</span></div>` +
            (doc ? `<div class="stmt-doc">${esc(doc)}</div>` : "") +
            `<pre class="stmt-code">${highlightLean(sig)}</pre>` +
            `</div>`;
        }
        return `<div class="decl-row"><span class="grow">${nameHtml}</span><span class="stmt-actions">${acts}</span></div>`;
      };
      const primaryDecls = s.decls.slice(0, 4);
      const extraDecls = s.decls.slice(4);
      html += `<div class="section-title">Key Lean declarations (${int(s.decls.length)})</div>` +
        `<div class="stmt-list">${primaryDecls.map(renderStdDecl).join("")}</div>`;
      if (extraDecls.length) {
        html += `<details class="std-more-decls"><summary>Show ${int(extraDecls.length)} more declaration${extraDecls.length === 1 ? "" : "s"}</summary>` +
          `<div class="stmt-list">${extraDecls.map(renderStdDecl).join("")}</div></details>`;
      }
    }

    // 5b. Companion necessity counterexamples
    if (s.counterexamples && s.counterexamples.length) {
      html += `<div class="section-title">Companion necessity counterexamples (${int(s.counterexamples.length)})</div>` +
        `<div class="decl-list">` + s.counterexamples.map(([ceName, ceMod, ceLine]) => {
          const fullMod = `CslibFrontier.${ceMod}`;
          const modRel = fullMod.replace(/\./g, "/") + ".lean";
          return `<div class="decl-row"><span class="grow">` +
            `<span class="tbadge tb-warn tbadge-sm" style="margin-right:6px">⊘</span>` +
            `<a href="${esc(V.apiDecl(fullMod, ceName))}"><code>${esc(ceName)}</code></a>` +
            `</span><span class="stmt-actions">` +
            `<a href="modules.html#m=${encodeURIComponent(ceMod)}">Module</a>` +
            `<a href="${esc(V.source(modRel, ceLine || undefined))}">${ceLine ? `#L${int(ceLine)}` : "Source"}</a>` +
            `</span></div>`;
        }).join("") + `</div>`;
    }

    // 6. Formalized Lean Modules
    if (s.modules && s.modules.length) {
      html += `<div class="section-title">Formalized Lean modules (${int(s.modules.length)})</div>` +
        `<div class="decl-list">` + s.modules.map((m) =>
          `<div class="decl-row"><span class="grow"><a href="modules.html#m=${encodeURIComponent(m)}"><code>${esc(m)}</code></a></span>` +
          `<span class="stmt-actions"><a href="${esc(V.apiModule(m))}">API</a><a href="atlas.html#m=${encodeURIComponent(m)}">Atlas</a></span></div>`
        ).join("") + `</div>`;
    }

    // 7. Test Vectors & Witnesses
    html += `<div class="section-title">Test vectors &amp; witnesses (${int((s.tests || []).length)})</div>`;
    if (s.tests && s.tests.length) {
      html += `<div class="namelist" style="margin-bottom:6px">` + s.tests.map((tp) => {
        const shortT = tp.replace(/^CslibFrontierTests\//, "");
        return `<a href="${esc(V.source(tp))}"><code>${esc(shortT)}</code></a>`;
      }).join("") + `</div>`;
    }
    if (s.tests_note) {
      html += `<p class="small muted" style="margin:0;max-width:78ch">${esc(s.tests_note)}</p>`;
    }

    // 8. Linked Registered Results
    if (s.results && s.results.length) {
      html += `<div class="section-title">Linked registered results (${int(s.results.length)})</div>` +
        `<ul style="margin:0;padding-left:18px">` +
        s.results.map(([rid, title]) =>
          `<li class="small"><a href="results.html#r=${encodeURIComponent(rid)}"><b>${esc(title)}</b></a> <code class="muted">${esc(rid)}</code></li>`
        ).join("") + `</ul>`;
    }

    detailEl.innerHTML = html;
    detailEl.querySelectorAll("button.ed-copy-btn").forEach((btn) => {
      btn.onclick = () => V.copyLeanSnippet(btn, btn.dataset.copyMod, btn.dataset.copyDecl);
    });
    listEl.querySelectorAll("tbody tr").forEach((tr) => tr.setAttribute("aria-selected", String(+tr.dataset.i === i)));
    if (updateUrl) pushHash();
    if (window.innerWidth <= 900) detailEl.scrollIntoView({ behavior: "smooth", block: "start" });
  }

  // ---- Collapsible Spec-Author Review Guide (per-body, switches with filter) ----------------
  function renderReviewGuide() {
    if (!guideEl) return;
    const guideEntries = Object.entries(REVIEW_GUIDES).filter(([, steps]) => steps && steps.length);
    if (!guideEntries.length && !DEFAULT_GUIDE.length) {
      guideEl.innerHTML = "";
      return;
    }
    const wasOpen = Boolean(guideEl.querySelector("details[open]"));
    const openAttr = wasOpen ? " open" : "";
    if (state.body && REVIEW_GUIDES[state.body] && REVIEW_GUIDES[state.body].length) {
      const bMeta = bodyByKey.get(state.body);
      const bLbl = bMeta ? bMeta.label : state.body;
      const steps = REVIEW_GUIDES[state.body];
      guideEl.innerHTML =
        `<details class="card std-guide"${openAttr}>` +
        `<summary><b>Spec-Author Review Guide — ${esc(bLbl)}</b> (${int(steps.length)} steps)</summary>` +
        `<ol class="std-guide-list">` +
        steps.map((step) => `<li><b>${esc(step.title)}:</b> ${esc(step.detail)}</li>`).join("") +
        `</ol></details>`;
      return;
    }
    if (guideEntries.length > 1) {
      const sections = guideEntries.map(([bKey, steps]) => {
        const bMeta = bodyByKey.get(bKey);
        const bLbl = bMeta ? bMeta.label : bKey;
        return `<div class="std-guide-body"><h4>${bodyDot(bKey)}${esc(bLbl)}</h4>` +
          `<ol class="std-guide-list">` +
          steps.map((step) => `<li><b>${esc(step.title)}:</b> ${esc(step.detail)}</li>`).join("") +
          `</ol></div>`;
      }).join("");
      guideEl.innerHTML =
        `<details class="card std-guide"${openAttr}>` +
        `<summary><b>Spec-Author Review Guides</b> — how to audit formalized standards across all ${int(guideEntries.length)} bodies</summary>` +
        sections + `</details>`;
      return;
    }
    const steps = guideEntries.length ? guideEntries[0][1] : DEFAULT_GUIDE;
    guideEl.innerHTML =
      `<details class="card std-guide"${openAttr}>` +
      `<summary><b>Spec-Author Review Guide</b> — how to audit a formalized cryptographic standard in cslib-frontier (${int(steps.length)} steps)</summary>` +
      `<ol class="std-guide-list">` +
      steps.map((step) => `<li><b>${esc(step.title)}:</b> ${esc(step.detail)}</li>`).join("") +
      `</ol></details>`;
  }

  // ---- URL hash deep-linking ----------------------------------------------------------------
  function applyHash(initial = false) {
    const h = V.getHash();
    state.q = (h.q || "").trim().toLowerCase();
    qEl.value = h.q || "";
    state.body = h.body && bodyByKey.has(h.body) ? h.body : "";
    const rawBadge = h.badge || "";
    state.badge = badgeBySlug.get(rawBadge) || (badgeMeta.has(rawBadge) ? rawBadge : "");
    state.trust = normalizeTrustFilter(h.trust || "");
    state.sort = h.sort && sortOpts.some(([v]) => v === h.sort) ? h.sort : "catalog";
    syncControls();
    if (h.s && byId.has(h.s)) {
      const idx = byId.get(h.s);
      render(false);
      if (initial || idx !== state.sel) select(idx, false);
    } else if (initial) {
      render(false);
      if (!ITEMS.length) {
        detailEl.innerHTML = `<p class="empty">No standards catalogs (<code>results/standards-*.md</code>) were present in this build.</p>`;
      } else {
        const firstRow = listEl.querySelector("tbody tr[data-i]");
        if (firstRow) select(+firstRow.dataset.i, false);
      }
    } else {
      state.sel = null;
      render(false);
      const firstRow = listEl.querySelector("tbody tr[data-i]");
      detailEl.innerHTML = firstRow
        ? `<p class="empty">Select a standard from the list to inspect its Lean modules, declarations, test vectors, and hardness assumptions.</p>`
        : `<p class="empty">No standards match the current filters.</p>`;
    }
  }

  applyHash(true);
  window.addEventListener("hashchange", () => applyHash(false));
})();
