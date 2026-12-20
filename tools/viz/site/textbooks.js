// Textbook coverage map: all-books scorecard, 4-kind breakdowns, interactive chapter charts,
// and searchable audit item tables (including explicit Not reusable rationales).
"use strict";
(() => {
  const { data, int, esc, date, highlightLean } = V;
  V.header("Books");

  const TB = data.textbooks || {};
  const DECL_LINKS = TB.decl_links || {};
  const DECL_SIGS = TB.decl_sigs || {};
  const PLAYGROUNDS = TB.playgrounds || {};
  const COUNTEREXAMPLES = TB.counterexamples || {};
  const KINDS = TB.kinds && TB.kinds.length ? TB.kinds : ["Definition", "Theorem", "Lemma", "Exercise"];
  const KIND_PLURAL = {
    Definition: "Definitions",
    Theorem: "Theorems",
    Lemma: "Lemmas",
    Exercise: "Exercises",
  };
  const CLASSES = TB.classes && TB.classes.length ? TB.classes : [
    "Covered",
    "Covered, source corrected",
    "Partial",
    "Source issue",
    "Not located",
    "Not reusable",
    "Other",
  ];
  const DEFAULT_CLASS_DESC = {
    "Covered": "Formalized in cslib-frontier matching the source statement and conventions.",
    "Covered, source corrected": "Formalized after correcting a documented defect or typo in the primary source.",
    "Partial": "Partially formalized; remaining hypotheses, bounds, or subparts are noted in the audit.",
    "Source issue": "Source statement is false as printed, under-specified, or an open problem.",
    "Not located": "In-scope formalizable item not yet located in cslib-frontier.",
    "Not reusable": "Recognized as not reusable or not helpful to formalize (e.g., routine drill exercise, prose remark, or concrete numerical example); excluded from the formalizable denominator. Every row carries an explicit rationale.",
    "Other": "Unverified or other audit disposition.",
  };
  const CLASS_DESC = Object.assign({}, DEFAULT_CLASS_DESC, TB.class_descriptions || {});
  const DEFAULT_CLASS_TOKEN = {
    "Covered": "--s1",
    "Covered, source corrected": "--s3",
    "Partial": "--s4",
    "Source issue": "--s8",
    "Not located": "--neutral",
    "Not reusable": "--not-reusable",
    "Other": "--other",
  };
  const CLASS_TOKEN = Object.assign({}, DEFAULT_CLASS_TOKEN, TB.class_tokens || {});

  const isNR = (c) => c === "Not reusable";
  const classColor = (c) => `var(${CLASS_TOKEN[c] || "--other"})`;
  const kindPlural = (k) => KIND_PLURAL[k] || `${k}s`;
  const kindSlug = (k) => String(k || "other").toLowerCase().replace(/[^a-z0-9]+/g, "-");
  const swatchCls = (c) => (isNR(c) ? " bk-hatched" : "");
  const swatchStyle = (c) => (isNR(c) ? "" : `background:${classColor(c)}`);
  const fmtPct = (v) => (v == null || Number.isNaN(v) ? "—" : `${Number(v).toFixed(1)}%`);
  const fmtPctInt = (v) => (v == null || Number.isNaN(v) ? "—" : `${Math.round(Number(v))}%`);
  const tipAttr = (lines) => {
    const text = Array.isArray(lines) ? lines.filter(Boolean).join("\n") : String(lines || "");
    return text ? ` data-tip="${esc(text).replace(/\n/g, "&#10;")}"` : "";
  };
  const safeHref = (url) => esc(String(url || ""));

  const resultTitle = new Map(((data.results && data.results.results) || []).map((r) => [r.id, r.title]));
  const dates = (data.daily && data.daily.dates) || [];

  // Map row tuple column indices from contract row_fields (backward-compatible with v1/v2).
  const DEFAULT_FIELDS = [
    "id", "chapter", "title", "cls", "status", "line", "theorems", "results",
    "kind", "raw_kind", "rationale", "source_path", "page",
  ];
  const rowFields = TB.row_fields && TB.row_fields.length ? TB.row_fields : DEFAULT_FIELDS;
  const COL = {};
  rowFields.forEach((f, i) => { COL[f] = i; });
  const getCol = (r, name, fallback) => {
    const idx = COL[name];
    return idx != null && idx < r.length ? r[idx] : fallback;
  };

  function computeSummary(rows) {
    const counts = {};
    CLASSES.forEach((c) => { counts[c] = 0; });
    rows.forEach((r) => {
      counts[r.cls] = (counts[r.cls] || 0) + 1;
    });
    const total = rows.length;
    const coveredDirect = counts["Covered"] || 0;
    const sourceCorrected = counts["Covered, source corrected"] || 0;
    const covered = coveredDirect + sourceCorrected;
    const partial = counts["Partial"] || 0;
    const sourceIssue = counts["Source issue"] || 0;
    const notLocated = counts["Not located"] || 0;
    const notReusable = counts["Not reusable"] || 0;
    const other = counts["Other"] || 0;
    const formalizable = Math.max(0, total - notReusable);
    const remaining = Math.max(0, formalizable - covered);
    const pct = (n, d) => (d > 0 ? Math.round((1000 * n) / d) / 10 : null);
    return {
      total,
      formalizable,
      covered,
      covered_direct: coveredDirect,
      source_corrected: sourceCorrected,
      partial,
      source_issue: sourceIssue,
      not_located: notLocated,
      not_reusable: notReusable,
      other,
      remaining,
      counts,
      covered_of_formalizable_pct: pct(covered, formalizable),
      covered_of_total_pct: pct(covered, total),
      partial_of_formalizable_pct: pct(partial, formalizable),
      not_reusable_pct: pct(notReusable, total),
    };
  }

  function normalizeSummary(s, fallbackRows) {
    if (!s || typeof s.total !== "number") return computeSummary(fallbackRows || []);
    const counts = {};
    CLASSES.forEach((c) => { counts[c] = (s.counts && s.counts[c]) || 0; });
    return Object.assign({}, s, { counts });
  }

  function sortChapterKeys(a, b) {
    const na = /^\d+$/.test(a), nb = /^\d+$/.test(b);
    if (na && nb) return Number(a) - Number(b);
    if (na !== nb) return na ? -1 : 1;
    return a.localeCompare(b, undefined, { numeric: true });
  }

  function normalizeBook(raw, citationIndex = false) {
    const rows = (raw.rows || []).map((r) => {
      const ch = getCol(r, "chapter", "");
      const chKey = ch == null ? "" : String(ch);
      const id = String(getCol(r, "id", "") ?? "");
      const title = String(getCol(r, "title", "") ?? "");
      const cls = String(getCol(r, "cls", "Other") || "Other");
      const status = String(getCol(r, "status", cls) || cls);
      const line = Number(getCol(r, "line", 0)) || 0;
      const thmsRaw = getCol(r, "theorems", []);
      const theorems = Array.isArray(thmsRaw) ? thmsRaw.map(String) : [];
      const resRaw = getCol(r, "results", []);
      const results = Array.isArray(resRaw) ? resRaw.map(String) : [];
      const kind = String(getCol(r, "kind", "Theorem") || "Theorem");
      const rawKind = String(getCol(r, "raw_kind", "") || "");
      const rationale = String(getCol(r, "rationale", "") || "");
      const sourcePath = String(getCol(r, "source_path", raw.path) || raw.path || "");
      const page = String(getCol(r, "page", "") || "");
      const resTitles = results.map((rid) => resultTitle.get(rid) || rid).join(" ");
      const searchHay = `${id} ${title} ${kind} ${rawKind} ${cls} ${status} ${theorems.join(" ")} ${resTitles} ${rationale} ${page}`.toLowerCase();
      return {
        id, ch, chKey, title, cls, status, line, theorems, results,
        kind, rawKind, rationale, sourcePath, page, searchHay,
      };
    });

    const summary = normalizeSummary(raw.summary, rows);
    const byKind = {};
    KINDS.forEach((k) => {
      const provided = raw.by_kind && raw.by_kind[k];
      byKind[k] = provided ? normalizeSummary(provided, null)
        : computeSummary(rows.filter((r) => r.kind === k));
    });

    let chapters;
    if (Array.isArray(raw.chapters) && raw.chapters.length) {
      chapters = raw.chapters.map((c) => {
        const key = String(c.key != null ? c.key : c.chapter);
        const chRows = rows.filter((r) => r.chKey === key);
        const chByKind = {};
        KINDS.forEach((k) => {
          const p = c.by_kind && c.by_kind[k];
          chByKind[k] = p ? normalizeSummary(p, null)
            : computeSummary(chRows.filter((r) => r.kind === k));
        });
        return {
          chapter: c.chapter,
          key,
          label: String(c.label != null ? c.label : key),
          title: String(c.title || ""),
          summary: normalizeSummary(c.summary, chRows),
          byKind: chByKind,
        };
      });
    } else {
      const keys = [...new Set(rows.map((r) => r.chKey))].sort(sortChapterKeys);
      chapters = keys.map((key) => {
        const chRows = rows.filter((r) => r.chKey === key);
        const chByKind = {};
        KINDS.forEach((k) => {
          chByKind[k] = computeSummary(chRows.filter((r) => r.kind === k));
        });
        return {
          chapter: /^\d+$/.test(key) ? Number(key) : key,
          key,
          label: /^\d+$/.test(key) ? key : `App. ${key}`,
          title: "",
          summary: computeSummary(chRows),
          byKind: chByKind,
        };
      });
    }

    const chapterByKey = new Map(chapters.map((c) => [c.key, c]));
    return {
      key: String(raw.key || ""),
      title: String(raw.title || raw.key || ""),
      shortTitle: String(raw.short_title || raw.title || raw.key || ""),
      authors: String(raw.authors || ""),
      edition: String(raw.edition || ""),
      path: String(raw.path || ""),
      bibKey: raw.bib_key || null,
      citationIndex,
      exercisesPath: raw.exercises_path ? String(raw.exercises_path) : null,
      covered: Array.isArray(raw.covered) ? raw.covered : [],
      summary,
      byKind,
      chapters,
      chapterByKey,
      rows,
    };
  }

  const auditedBooks = (TB.books || []).map((b) => normalizeBook(b));
  const citationIndexes = (TB.citation_indexes || []).map((b) => normalizeBook(b, true));
  const books = [...auditedBooks, ...citationIndexes];
  const allRows = auditedBooks.flatMap((b) => b.rows);
  const aggSummary = normalizeSummary(TB.summary, allRows);
  const aggByKind = {};
  KINDS.forEach((k) => {
    const provided = TB.by_kind && TB.by_kind[k];
    aggByKind[k] = provided ? normalizeSummary(provided, null)
      : computeSummary(allRows.filter((r) => r.kind === k));
  });

  // Mount points (gracefully handles pages without #scorecard).
  const booksRoot = document.getElementById("books");
  let scorecardRoot = document.getElementById("scorecard");
  if (!scorecardRoot && booksRoot) {
    scorecardRoot = document.createElement("div");
    scorecardRoot.id = "scorecard";
    booksRoot.parentNode.insertBefore(scorecardRoot, booksRoot);
  }

  if (!books.length) {
    if (scorecardRoot) scorecardRoot.innerHTML = "";
    if (booksRoot) booksRoot.innerHTML = `<div class="card"><p class="empty">No textbook audits are loaded in this build.</p></div>`;
    return;
  }

  const indexesRoot = document.getElementById("citation-indexes");
  if (indexesRoot && citationIndexes.length) {
    indexesRoot.innerHTML = `<p class="sub">Citation indexes: ${citationIndexes.map((b) =>
      `<a href="#book=${encodeURIComponent(b.key)}">${esc(b.title)}</a>`).join(" · ")}</p>`;
  }

  // ---- shared stacked horizontal bar builder ------------------------------------------------
  function stackedBar(summary, opts = {}) {
    const includeNR = opts.includeNR !== false;
    const sizeCls = opts.size ? ` ${opts.size}` : "";
    const prefix = opts.prefix || "";
    const vis = includeNR ? CLASSES : CLASSES.filter((c) => !isNR(c));
    const denom = vis.reduce((acc, c) => acc + (summary.counts[c] || 0), 0);
    if (!denom) {
      return `<div class="bk-bar${sizeCls} bk-bar-empty"${tipAttr(`${prefix ? prefix + ": " : ""}0 items`)}></div>`;
    }
    const segs = vis.map((c) => {
      const n = summary.counts[c] || 0;
      if (!n) return "";
      const pct = (100 * n) / denom;
      const lines = [
        `${prefix ? prefix + " · " : ""}${c}: ${int(n)} (${pct.toFixed(1)}% of ${includeNR ? "all audited" : "formalizable"})`,
      ];
      if (includeNR && !isNR(c) && summary.formalizable > 0) {
        lines.push(`${((100 * n) / summary.formalizable).toFixed(1)}% of ${int(summary.formalizable)} formalizable`);
      }
      if (CLASS_DESC[c]) lines.push(CLASS_DESC[c]);
      return `<span class="${swatchCls(c).trim()}" style="width:${pct.toFixed(3)}%;${swatchStyle(c)}"${tipAttr(lines)}></span>`;
    }).join("");
    return `<div class="bk-bar${sizeCls}">${segs}</div>`;
  }

  // ---- per-book controller registry for URL hash deep-linking -------------------------------
  const bookControllers = new Map();

  function syncBookHash(bookKey, st) {
    V.setHash({
      book: bookKey,
      ch: st.ch != null ? st.ch : "",
      disp: st.cls || "",
      kind: st.kind || "",
      scope: st.scope === "all" ? "" : st.scope,
      mode: st.mode === "pct" ? "" : st.mode,
      q: st.qRaw || "",
    });
  }

  // ---- smooth jump to book card -------------------------------------------------------------
  function jumpToBook(key, updateHash = true) {
    const el = document.getElementById(`book-${key}`);
    if (!el) return;
    el.scrollIntoView({ behavior: "smooth", block: "start" });
    el.classList.remove("bk-flash");
    void el.offsetWidth;
    el.classList.add("bk-flash");
    setTimeout(() => el.classList.remove("bk-flash"), 1300);
    if (updateHash) {
      const ctrl = bookControllers.get(key);
      if (ctrl) syncBookHash(key, ctrl.st);
      else V.setHash({ book: key });
    }
  }

  // ---- 1. Top-level Aggregate + All-Books Comparison Scorecard ------------------------------
  const totalChapters = auditedBooks.reduce((acc, b) => acc + b.chapters.length, 0);
  const scState = { sort: "default", desc: true, barScope: "all" };

  function kindCellHtml(label, ks) {
    const tip = [
      `${label}`,
      `Formalizable covered: ${fmtPct(ks.covered_of_formalizable_pct)} (${int(ks.covered)} / ${int(ks.formalizable)})`,
      ks.source_corrected ? `  including ${int(ks.source_corrected)} source-corrected` : "",
      `Partial: ${int(ks.partial)} · Source issue: ${int(ks.source_issue)} · Not located: ${int(ks.not_located)}`,
      `Not reusable: ${int(ks.not_reusable)} / ${int(ks.total)} (${fmtPct(ks.not_reusable_pct)})`,
    ];
    if (ks.formalizable === 0) {
      const sub = ks.not_reusable > 0 ? `${int(ks.not_reusable)} NR` : "0";
      return `<td class="r bk-kind-cell"${tipAttr(tip)}><div class="bk-kind-pct bk-na">—</div><div class="bk-cell-sub num">${sub}</div></td>`;
    }
    const pct = ks.covered_of_formalizable_pct != null ? ks.covered_of_formalizable_pct : 0;
    return `<td class="r bk-kind-cell"${tipAttr(tip)}>` +
      `<div class="bk-kind-pct num">${fmtPct(ks.covered_of_formalizable_pct)}</div>` +
      `<div class="bk-cell-sub num">${int(ks.covered)}/${int(ks.formalizable)}</div>` +
      `<div class="bk-mini-track" aria-hidden="true"><div class="bk-mini-fill" style="width:${Math.min(100, Math.max(0, pct)).toFixed(1)}%"></div></div>` +
      `</td>`;
  }

  function nrCellHtml(label, s, byKind) {
    const breakdown = KINDS.map((k) => {
      const nr = (byKind[k] && byKind[k].not_reusable) || 0;
      return nr > 0 ? `${kindPlural(k)}: ${int(nr)}` : "";
    }).filter(Boolean).join(" · ");
    const tip = [
      `${label} · Not reusable`,
      `${int(s.not_reusable)} of ${int(s.total)} items (${fmtPct(s.not_reusable_pct)})`,
      breakdown ? `By kind: ${breakdown}` : "No items classified as Not reusable.",
      CLASS_DESC["Not reusable"],
    ];
    const zeroCls = s.not_reusable === 0 ? " bk-nr-zero" : "";
    return `<td class="r"${tipAttr(tip)}>` +
      `<span class="bk-nr-badge${zeroCls} num"><span class="dot bk-hatched"></span>${fmtPct(s.not_reusable_pct)}</span>` +
      `<div class="bk-cell-sub num">${int(s.not_reusable)}/${int(s.total)}</div>` +
      `</td>`;
  }

  function renderScorecard() {
    if (!scorecardRoot || !auditedBooks.length) return;
    const includeNR = scState.barScope === "all";
    const kindNote = KINDS.map((k) => `${int(aggByKind[k].total)} ${kindPlural(k).toLowerCase()}`).join(" · ");
    const kpiHtml = `<div class="tiles bk-kpis">` +
      `<div class="card tile"><div class="label">Formalizable coverage</div>` +
      `<div class="value num">${fmtPct(aggSummary.covered_of_formalizable_pct)}</div>` +
      `<div class="delta num"><b>${int(aggSummary.covered)}</b> of ${int(aggSummary.formalizable)} formalizable</div>` +
      `<div class="note num">${fmtPct(aggSummary.covered_of_total_pct)} of all ${int(aggSummary.total)} audited${aggSummary.source_corrected ? ` · ${int(aggSummary.source_corrected)} source-corrected` : ""}</div></div>` +
      `<div class="card tile"><div class="label">Audited textbooks</div>` +
      `<div class="value num">${int(auditedBooks.length)}</div>` +
      `<div class="delta num"><b>${int(aggSummary.total)}</b> items · <b>${int(totalChapters)}</b> chapters</div>` +
      `<div class="note">${esc(kindNote)}</div></div>` +
      `<div class="card tile"><div class="label">Remaining in scope</div>` +
      `<div class="value num">${int(aggSummary.remaining)}</div>` +
      `<div class="delta num"><b>${int(aggSummary.partial)}</b> partial · <b>${int(aggSummary.not_located)}</b> not located</div>` +
      `<div class="note num">${aggSummary.source_issue ? `${int(aggSummary.source_issue)} source ${aggSummary.source_issue === 1 ? "issue" : "issues"} flagged` : "Formalizable items not yet fully covered"}</div></div>` +
      `<div class="card tile"><div class="label">Not reusable / out of scope</div>` +
      `<div class="value num">${fmtPct(aggSummary.not_reusable_pct)}</div>` +
      `<div class="delta num"><b>${int(aggSummary.not_reusable)}</b> of ${int(aggSummary.total)} items</div>` +
      `<div class="note">Excluded with concrete audit rationale</div></div>` +
      `</div>`;

    const aggLegend = CLASSES.filter((c) => (aggSummary.counts[c] || 0) > 0).map((c) => {
      const n = aggSummary.counts[c];
      const pctAll = aggSummary.total ? ((100 * n) / aggSummary.total).toFixed(1) : "0.0";
      const tip = [
        `${c}: ${int(n)} items (${pctAll}% of all audited)`,
        !isNR(c) && aggSummary.formalizable ? `${((100 * n) / aggSummary.formalizable).toFixed(1)}% of formalizable` : "",
        CLASS_DESC[c],
      ];
      return `<span class="tag"${tipAttr(tip)}><span class="key${swatchCls(c)}" style="${swatchStyle(c)}"></span>${esc(c)} <span class="num">${int(n)} (${pctAll}%)</span></span>`;
    }).join("");

    const aggBarHtml = `<div class="card bk-agg-card">` +
      `<div class="bk-agg-head"><h2>Aggregate coverage across ${int(auditedBooks.length)} audited ${auditedBooks.length === 1 ? "book" : "books"}</h2>` +
      `<span class="small num"><b>${fmtPct(aggSummary.covered_of_formalizable_pct)}</b> of formalizable covered (${int(aggSummary.covered)}/${int(aggSummary.formalizable)}) · ` +
      `<b>${fmtPct(aggSummary.not_reusable_pct)}</b> not reusable (${int(aggSummary.not_reusable)}/${int(aggSummary.total)})</span></div>` +
      stackedBar(aggSummary, { includeNR: true, size: "bk-bar-lg", prefix: "All books" }) +
      `<div class="legend" style="margin-top:8px">${aggLegend}</div>` +
      `</div>`;

    // Sort books for the comparison scorecard.
    const sortedBooks = auditedBooks.slice();
    if (scState.sort !== "default") {
      const dir = scState.desc ? -1 : 1;
      const numVal = (v) => (v == null ? -1 : v);
      sortedBooks.sort((a, b) => {
        if (scState.sort === "book") {
          return a.shortTitle.localeCompare(b.shortTitle) * dir;
        }
        let va, vb;
        if (scState.sort === "coverage") {
          va = numVal(a.summary.covered_of_formalizable_pct);
          vb = numVal(b.summary.covered_of_formalizable_pct);
        } else if (scState.sort === "not_reusable") {
          va = numVal(a.summary.not_reusable_pct);
          vb = numVal(b.summary.not_reusable_pct);
        } else {
          va = numVal(a.byKind[scState.sort] && a.byKind[scState.sort].covered_of_formalizable_pct);
          vb = numVal(b.byKind[scState.sort] && b.byKind[scState.sort].covered_of_formalizable_pct);
        }
        if (va !== vb) return (va < vb ? -1 : 1) * dir;
        return b.summary.total - a.summary.total || a.shortTitle.localeCompare(b.shortTitle);
      });
    }

    const cols = [
      ["book", "Book", false],
      ["coverage", "Formalizable coverage", false],
      ...KINDS.map((k) => [k, `${kindPlural(k)} %`, true]),
      ["not_reusable", "Not reusable %", true],
    ];
    const thHtml = cols.map(([id, label, right]) => {
      const active = scState.sort === id;
      const ariaSort = active ? (scState.desc ? "descending" : "ascending") : "none";
      const arrow = active ? (scState.desc ? " ↓" : " ↑") : "";
      return `<th scope="col" class="sortable${right ? " r" : ""}" data-sort="${esc(id)}" aria-sort="${ariaSort}">${esc(label)}${arrow}</th>`;
    }).join("");

    const bodyHtml = sortedBooks.map((b) => {
      const s = b.summary;
      const covSub = includeNR
        ? `${fmtPct(s.covered_of_total_pct)} of ${int(s.total)}`
        : `${int(s.formalizable)} formalizable`;
      return `<tr data-jump="${esc(b.key)}">` +
        `<td class="bk-book-cell"><a href="#book-${esc(b.key)}" data-jump="${esc(b.key)}">${esc(b.shortTitle)}</a>` +
        `<div class="bk-book-sub">${b.edition ? `${esc(b.edition)} · ` : ""}<span class="num">${int(s.total)} items</span></div></td>` +
        `<td class="bk-cov-cell"><div class="bk-cov-top"><span class="bk-cov-pct num">${fmtPct(s.covered_of_formalizable_pct)} <span class="small" style="font-weight:400">(${int(s.covered)}/${int(s.formalizable)})</span></span><span class="bk-cell-sub num">${covSub}</span></div>` +
        `${stackedBar(s, { includeNR, prefix: b.shortTitle })}</td>` +
        KINDS.map((k) => kindCellHtml(`${b.shortTitle} · ${kindPlural(k)}`, b.byKind[k])).join("") +
        nrCellHtml(b.shortTitle, s, b.byKind) +
        `</tr>`;
    }).join("");

    const footCovSub = includeNR
      ? `${fmtPct(aggSummary.covered_of_total_pct)} of ${int(aggSummary.total)}`
      : `${int(aggSummary.formalizable)} formalizable`;
    const footHtml = `<tfoot><tr>` +
      `<td class="bk-book-cell">All ${int(auditedBooks.length)} ${auditedBooks.length === 1 ? "book" : "books"}<div class="bk-book-sub num">${int(aggSummary.total)} items · ${int(aggSummary.formalizable)} formalizable</div></td>` +
      `<td class="bk-cov-cell"><div class="bk-cov-top"><span class="bk-cov-pct num">${fmtPct(aggSummary.covered_of_formalizable_pct)} <span class="small" style="font-weight:400">(${int(aggSummary.covered)}/${int(aggSummary.formalizable)})</span></span><span class="bk-cell-sub num">${footCovSub}</span></div>` +
      `${stackedBar(aggSummary, { includeNR, prefix: "All books" })}</td>` +
      KINDS.map((k) => kindCellHtml(`All books · ${kindPlural(k)}`, aggByKind[k])).join("") +
      nrCellHtml("All books", aggSummary, aggByKind) +
      `</tr></tfoot>`;

    const scorecardHtml = `<section class="card bk-scorecard" aria-label="Coverage scorecard">` +
      `<div class="bk-scorecard-head"><div><h2>Coverage scorecard</h2>` +
      `<div class="small">Percentages show <b>covered ÷ formalizable</b> items; hover any cell for <b>Not reusable %</b> and full breakdown. Click a book to jump to its card.</div></div>` +
      `<div class="seg" role="group" aria-label="Scorecard bar scope">` +
      `<button type="button" data-bscope="all" aria-pressed="${includeNR}">Full book</button>` +
      `<button type="button" data-bscope="formalizable" aria-pressed="${!includeNR}">Formalizable only</button>` +
      `</div></div>` +
      `<div class="bk-scorecard-wrap"><table><thead><tr>${thHtml}</tr></thead><tbody>${bodyHtml}</tbody>${footHtml}</table></div>` +
      `</section>`;

    scorecardRoot.innerHTML = kpiHtml + aggBarHtml + scorecardHtml;

    scorecardRoot.querySelectorAll("button[data-bscope]").forEach((btn) => {
      btn.onclick = () => {
        scState.barScope = btn.dataset.bscope;
        renderScorecard();
      };
    });
    scorecardRoot.querySelectorAll("th[data-sort]").forEach((th) => {
      th.onclick = () => {
        const col = th.dataset.sort;
        if (scState.sort === col) scState.desc = !scState.desc;
        else { scState.sort = col; scState.desc = col !== "book"; }
        renderScorecard();
      };
    });
    scorecardRoot.querySelectorAll("tbody tr[data-jump]").forEach((tr) => {
      tr.onclick = (ev) => {
        const a = ev.target.closest("a");
        if (a) ev.preventDefault();
        jumpToBook(tr.dataset.jump, true);
      };
    });
  }

  renderScorecard();

  // ---- 2. Per-Book Rich Cards ---------------------------------------------------------------
  books.forEach((book, bookIdx) => {
    const s = book.summary;
    const sec = document.createElement("section");
    sec.className = "card bk-card";
    sec.id = `book-${book.key}`;

    const st = {
      mode: "pct",       // default "% of chapter" so coverage percentages jump off immediately
      scope: "all",      // "all" (Include Not reusable) | "formalizable" (Formalizable only)
      kind: null,        // null | "Definition" | "Theorem" | "Lemma" | "Exercise"
      ch: null,          // null | chapter key string
      cls: null,         // null | canonical class
      q: "",             // lowercase search query
      qRaw: "",          // trimmed search query as entered
      showAll: false,
    };

    const primaryTip = [
      `${book.shortTitle} · Formalizable coverage`,
      `Covered: ${int(s.covered_direct)} · Source corrected: ${int(s.source_corrected)} (total ${int(s.covered)})`,
      `Formalizable: ${int(s.formalizable)} of ${int(s.total)} items (${fmtPct(s.covered_of_total_pct)} of all audited)`,
    ];
    const nrTip = [
      `${book.shortTitle} · Not reusable / out of scope`,
      `${int(s.not_reusable)} of ${int(s.total)} audited items (${fmtPct(s.not_reusable_pct)})`,
      CLASS_DESC["Not reusable"],
    ];
    const partTip = [
      `${book.shortTitle} · Partial`,
      `${int(s.partial)} of ${int(s.formalizable)} formalizable items (${fmtPct(s.partial_of_formalizable_pct)})`,
      CLASS_DESC["Partial"],
    ];

    const pillsHtml =
      `<span class="bk-metric-pill bk-metric-primary"${tipAttr(primaryTip)}>` +
      `<span class="dot" style="background:${classColor("Covered")}"></span>` +
      `<b class="num">${fmtPct(s.covered_of_formalizable_pct)}</b> of formalizable covered ` +
      `<span class="muted num">(${int(s.covered)}/${int(s.formalizable)})</span></span>` +
      `<span class="bk-metric-pill bk-metric-nr"${tipAttr(nrTip)}>` +
      `<span class="dot bk-hatched"></span>` +
      `<b class="num">${fmtPct(s.not_reusable_pct)}</b> not reusable ` +
      `<span class="muted num">(${int(s.not_reusable)}/${int(s.total)})</span></span>` +
      `<span class="bk-metric-pill"${tipAttr(partTip)}>` +
      `<span class="dot" style="background:${classColor("Partial")}"></span>` +
      `<b class="num">${fmtPct(s.partial_of_formalizable_pct)}</b> partial ` +
      `<span class="muted num">(${int(s.partial)}/${int(s.formalizable)})</span></span>` +
      (s.source_issue > 0
        ? `<span class="bk-metric-pill"${tipAttr([`${int(s.source_issue)} source issues`, CLASS_DESC["Source issue"]])}>` +
          `<span class="dot" style="background:${classColor("Source issue")}"></span>` +
          `<b class="num">${int(s.source_issue)}</b> source ${s.source_issue === 1 ? "issue" : "issues"}</span>`
        : "");

    const metaLinks = [
      book.edition ? `<span>${esc(book.edition)}</span>` : "",
      book.bibKey ? `<a href="${safeHref(V.apiRef(book.bibKey))}">Textbook citation</a>` : "",
      book.path ? `<a href="${safeHref(V.source(book.path))}">${book.citationIndex ? "Citation index and provenance" : "Audit markdown"}</a>` : "",
      book.exercisesPath ? `<a href="${safeHref(V.source(book.exercisesPath))}">Exercises audit</a>` : "",
      `<a href="#scorecard" class="bk-top-link">↑ All books</a>`,
    ].filter(Boolean).join(" · ");

    const kindMatrixRows = KINDS.map((k) => {
      const ks = book.byKind[k];
      const nrCls = ks.not_reusable > 0 ? " has-nr" : "";
      const nrTitle = `${int(ks.not_reusable)} of ${int(ks.total)} ${kindPlural(k).toLowerCase()} marked Not reusable (${fmtPct(ks.not_reusable_pct)})`;
      return `<button type="button" class="bk-kind-row" data-kind="${esc(k)}" aria-pressed="false">` +
        `<span class="bk-kind-label"><span class="bk-kdot bk-k-${kindSlug(k)}"></span>${esc(kindPlural(k))} <span class="bk-kind-count num">(${int(ks.total)})</span></span>` +
        `<span>${stackedBar(ks, { includeNR: true, size: "bk-bar-sm", prefix: kindPlural(k) })}</span>` +
        `<span class="bk-kind-stat num"><b>${fmtPct(ks.covered_of_formalizable_pct)}</b> <span class="muted">${int(ks.covered)}/${int(ks.formalizable)}</span></span>` +
        `<span class="bk-kind-nr${nrCls} num"${tipAttr(nrTitle)}>${ks.total ? `${fmtPct(ks.not_reusable_pct)} NR` : "—"}</span>` +
        `</button>`;
    }).join("");

    // Sparkline metadata.
    const series = book.covered;
    const hasSpark = dates.length >= 2 && series.length === dates.length;
    const firstVal = hasSpark ? series[0] : s.covered;
    const lastVal = hasSpark ? series[series.length - 1] : s.covered;
    const delta7 = hasSpark && series.length >= 8 ? lastVal - series[series.length - 8] : lastVal - firstVal;
    const deltaLabel = hasSpark
      ? (series.length >= 8 ? `${delta7 >= 0 ? "+" : "−"}${int(Math.abs(delta7))} in 7d` : `${delta7 >= 0 ? "+" : "−"}${int(Math.abs(delta7))} total`)
      : "";

    const kindChipsHtml =
      `<button type="button" class="chip" data-kchip="" aria-pressed="true">All <span class="muted num" style="margin-left:4px">${int(s.total)}</span></button>` +
      KINDS.map((k) => {
        const ks = book.byKind[k];
        return `<button type="button" class="chip" data-kchip="${esc(k)}" aria-pressed="false">` +
          `<span class="bk-kdot bk-k-${kindSlug(k)}" style="margin-right:5px"></span>${esc(kindPlural(k))}` +
          `<span class="muted num" style="margin-left:4px">${int(ks.total)}</span></button>`;
      }).join("");

    sec.innerHTML =
      `<div class="bk-head">` +
      `<div class="bk-title-block"><h2>${esc(book.title)}</h2><div class="bk-meta-links">${metaLinks}</div></div>` +
      (book.citationIndex ? "" : `<div class="bk-pills">${pillsHtml}</div>`) +
      `</div>` +
      (book.citationIndex ? `<p class="small">This index lists items cited in Lean. The item locators were collected from repository citations. Book-wide coverage is unknown.</p>` :
      `<div class="bk-overview">` +
      `<div class="bk-panel"><div class="bk-panel-head"><span class="bk-panel-title">Breakdown by kind</span><span class="small muted">click a row to filter</span></div>` +
      `<div class="bk-kind-matrix">${kindMatrixRows}</div></div>` +
      `<div class="bk-panel"><div class="bk-panel-head"><span class="bk-panel-title">Covered over time</span>` +
      `${deltaLabel ? `<span class="small num">${esc(deltaLabel)}</span>` : ""}</div>` +
      `<div class="bk-trend-val"><span class="big num">${int(s.covered)}</span><span class="small num">of ${int(s.formalizable)} formalizable</span></div>` +
      `${hasSpark ? `<svg class="bk-spark" role="img" aria-label="Covered items over time for ${esc(book.shortTitle)}"></svg><div class="bk-trend-dates"><span>${esc(date(dates[0]))}</span><span>${esc(date(dates[dates.length - 1]))}</span></div>` : `<p class="empty" style="margin:auto 0">Initial audited snapshot</p>`}` +
      `</div>` +
      `</div>`) +
      `<div class="bk-toolbar">` +
      (book.citationIndex ? "" : `<div class="bk-toggles">` +
      `<div class="seg" role="group" aria-label="Chapter chart scale for ${esc(book.shortTitle)}">` +
      `<button type="button" data-mode="pct" aria-pressed="true">% of chapter</button>` +
      `<button type="button" data-mode="count" aria-pressed="false">Item counts</button>` +
      `</div>` +
      `<div class="seg" role="group" aria-label="Item scope for ${esc(book.shortTitle)}">` +
      `<button type="button" data-scope="formalizable" aria-pressed="false">Formalizable only</button>` +
      `<button type="button" data-scope="all" aria-pressed="true">Include Not reusable</button>` +
      `</div>` +
      `</div>`) +
      `<div class="chips" role="group" aria-label="Filter by item kind for ${esc(book.shortTitle)}">${kindChipsHtml}</div>` +
      `</div>` +
      (book.citationIndex ? "" : `<div class="chart-wrap bars"></div><div class="bk-legend"></div>`) +
      `<div class="bk-table-bar">` +
      `<input type="search" class="bk-search" placeholder="Filter by item ID, title, Lean declaration, or rationale…" aria-label="Search items in ${esc(book.shortTitle)}">` +
      `<div class="bk-active-filters"></div>` +
      `</div>` +
      `<div class="rows"></div>`;

    booksRoot.appendChild(sec);

    if (hasSpark) {
      V.sparkline(sec.querySelector(".bk-spark"), dates, series, (v) => `${int(v)} covered`);
    }

    const topLink = sec.querySelector(".bk-top-link");
    if (topLink) {
      topLink.onclick = (ev) => {
        ev.preventDefault();
        if (scorecardRoot) scorecardRoot.scrollIntoView({ behavior: "smooth", block: "start" });
        V.setHash({});
      };
    }

    const barsEl = sec.querySelector(".bars");
    const legendEl = sec.querySelector(".bk-legend");
    const activeFiltersEl = sec.querySelector(".bk-active-filters");
    const rowsEl = sec.querySelector(".rows");
    const searchEl = sec.querySelector(".bk-search");
    const patId = `nr-hatch-${bookIdx}`;

    function syncControls() {
      sec.querySelectorAll("button[data-mode]").forEach((b) => {
        b.setAttribute("aria-pressed", String(b.dataset.mode === st.mode));
      });
      sec.querySelectorAll("button[data-scope]").forEach((b) => {
        b.setAttribute("aria-pressed", String(b.dataset.scope === st.scope));
      });
      sec.querySelectorAll("button[data-kchip]").forEach((b) => {
        const k = b.dataset.kchip || null;
        b.setAttribute("aria-pressed", String(k === st.kind));
      });
      sec.querySelectorAll("button.bk-kind-row").forEach((b) => {
        b.setAttribute("aria-pressed", String(b.dataset.kind === st.kind));
      });
    }

    function setKind(k) {
      st.kind = st.kind === k ? null : k;
      st.showAll = false;
      syncControls();
      renderAll(true);
    }

    sec.querySelectorAll("button[data-mode]").forEach((b) => {
      b.onclick = () => {
        st.mode = b.dataset.mode;
        syncControls();
        renderChart();
        syncBookHash(book.key, st);
      };
    });
    sec.querySelectorAll("button[data-scope]").forEach((b) => {
      b.onclick = () => {
        st.scope = b.dataset.scope;
        if (st.scope === "formalizable" && isNR(st.cls)) st.cls = null;
        st.showAll = false;
        syncControls();
        renderAll(true);
      };
    });
    sec.querySelectorAll("button[data-kchip]").forEach((b) => {
      b.onclick = () => {
        st.kind = b.dataset.kchip || null;
        st.showAll = false;
        syncControls();
        renderAll(true);
      };
    });
    sec.querySelectorAll("button.bk-kind-row").forEach((b) => {
      b.onclick = () => setKind(b.dataset.kind);
    });
    searchEl.oninput = () => {
      st.qRaw = searchEl.value.trim();
      st.q = st.qRaw.toLowerCase();
      st.showAll = false;
      renderTable();
      syncBookHash(book.key, st);
    };

    function chapterStats(chObj) {
      return st.kind ? chObj.byKind[st.kind] : chObj.summary;
    }

    // ---- Chapter SVG Chart ------------------------------------------------------------------
    function renderChart() {
      const chs = book.chapters;
      if (!chs.length) {
        barsEl.innerHTML = `<p class="empty">No chapters recorded for this textbook.</p>`;
        return;
      }
      const includeNR = st.scope === "all";
      const visClasses = includeNR ? CLASSES : CLASSES.filter((c) => !isNR(c));
      const chSums = chs.map(chapterStats);
      const totals = chSums.map((cs) => visClasses.reduce((acc, c) => acc + (cs.counts[c] || 0), 0));
      const grand = totals.reduce((a, b) => a + b, 0);

      if (grand === 0) {
        const msg = st.kind
          ? `No ${includeNR ? "" : "formalizable "}${kindPlural(st.kind).toLowerCase()} recorded in this textbook.`
          : `No ${includeNR ? "" : "formalizable "}items recorded in this textbook.`;
        barsEl.innerHTML = `<p class="empty" style="padding:18px 4px">${esc(msg)}</p>`;
        return;
      }

      const W = 960, H = 236;
      const m = { l: 44, r: 10, t: 22, b: 30 };
      const iw = W - m.l - m.r, ih = H - m.t - m.b;
      const bw = iw / chs.length;
      const barW = Math.min(48, Math.max(6, bw * 0.72));
      const isPct = st.mode === "pct";
      const nt = isPct ? { step: 25, max: 100 } : V.niceTicks(Math.max(1, ...totals), 4);
      const yMax = nt.max || 1;
      const anyFilter = st.ch != null || st.cls != null;

      let svg = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="${esc(book.shortTitle)} items by chapter and disposition">`;
      svg += `<defs><pattern id="${patId}" width="6" height="6" patternUnits="userSpaceOnUse" patternTransform="rotate(45)">` +
        `<rect width="6" height="6" fill="var(--not-reusable)"/>` +
        `<line x1="0" y1="0" x2="0" y2="6" stroke="var(--not-reusable-stripe)" stroke-width="3"/>` +
        `</pattern></defs>`;

      // Horizontal gridlines & Y-axis labels.
      for (let v = 0; v <= yMax + 1e-9; v += nt.step) {
        const y = m.t + ih - (v / yMax) * ih;
        const lbl = isPct ? `${Math.round(v)}%` : int(v);
        svg += `<line x1="${m.l}" x2="${W - m.r}" y1="${y.toFixed(1)}" y2="${y.toFixed(1)}" stroke="var(--line)"/>` +
          `<text x="${m.l - 7}" y="${(y + 4).toFixed(1)}" font-size="11" text-anchor="end" fill="var(--ink2)">${lbl}</text>`;
      }

      // Per-chapter bars.
      chs.forEach((chObj, j) => {
        const cs = chSums[j];
        const tot = totals[j];
        const colX = m.l + j * bw;
        const x = colX + (bw - barW) / 2;
        const isSelCh = st.ch === chObj.key;

        if (isSelCh) {
          svg += `<rect x="${(colX + 1).toFixed(1)}" y="${(m.t - 4).toFixed(1)}" width="${Math.max(4, bw - 2).toFixed(1)}" height="${(ih + 8).toFixed(1)}" rx="4" fill="var(--hover)" stroke="var(--focus)" stroke-width="1"/>`;
        }

        // Invisible full-column hit target so clicking/hovering anywhere in the column works.
        svg += `<rect x="${colX.toFixed(1)}" y="${m.t}" width="${bw.toFixed(1)}" height="${ih}" fill="transparent" data-ch="${esc(chObj.key)}" style="cursor:pointer"/>`;

        if (tot === 0) {
          // Chapter has 0 visible items in this filter/scope (e.g., all items Not reusable).
          const emptyH = 10;
          svg += `<rect x="${x.toFixed(1)}" y="${(m.t + ih - emptyH).toFixed(1)}" width="${barW.toFixed(1)}" height="${emptyH}" rx="2" fill="none" stroke="var(--axis)" stroke-dasharray="3 2" data-ch="${esc(chObj.key)}" style="cursor:pointer"/>`;
        } else {
          let y = m.t + ih;
          visClasses.forEach((c) => {
            const n = cs.counts[c] || 0;
            if (!n) return;
            const val = isPct ? (100 * n) / tot : n;
            const hgt = (val / yMax) * ih;
            y -= hgt;
            const fill = isNR(c) ? `url(#${patId})` : classColor(c);
            const isMatch = (!st.ch || st.ch === chObj.key) && (!st.cls || st.cls === c);
            const op = anyFilter && !isMatch ? ' opacity="0.35"' : "";
            const rh = Math.max(1.5, hgt - (hgt > 3 ? 1.2 : 0));
            const ry = y + (hgt > 3 ? 0.6 : 0);
            svg += `<rect x="${x.toFixed(1)}" y="${ry.toFixed(1)}" width="${barW.toFixed(1)}" height="${rh.toFixed(1)}" rx="2" fill="${fill}"${op} data-ch="${esc(chObj.key)}" data-cls="${esc(c)}" style="cursor:pointer"/>`;
          });

          // Crisp top-of-bar readout when columns have room.
          if (bw >= 24) {
            const topY = isPct ? m.t - 5 : Math.max(m.t - 5, m.t + ih - (tot / yMax) * ih - 5);
            const topTxt = isPct && !includeNR
              ? fmtPctInt(cs.covered_of_formalizable_pct)
              : String(tot);
            svg += `<text x="${(x + barW / 2).toFixed(1)}" y="${topY.toFixed(1)}" text-anchor="middle" font-size="9.5" fill="var(--muted)" data-ch="${esc(chObj.key)}" style="cursor:pointer">${esc(topTxt)}</text>`;
          }
        }

        // Chapter X-axis label.
        let axisLabel = chObj.label;
        if (bw < 36 && axisLabel.startsWith("App. ")) axisLabel = chObj.key;
        const lblFill = isSelCh ? "var(--ink)" : "var(--ink2)";
        const lblWeight = isSelCh ? ' font-weight="700"' : "";
        const lblSize = bw < 22 ? 9.5 : 11;
        svg += `<text x="${(x + barW / 2).toFixed(1)}" y="${H - 9}" text-anchor="middle" font-size="${lblSize}" fill="${lblFill}"${lblWeight} data-ch="${esc(chObj.key)}" style="cursor:pointer">${esc(axisLabel)}</text>`;
      });

      svg += `</svg>`;
      barsEl.innerHTML = svg;

      const svgEl = barsEl.querySelector("svg");
      svgEl.addEventListener("mousemove", (ev) => {
        const target = ev.target.closest("[data-ch]");
        if (!target) { V.hideTip(); return; }
        const chKey = target.dataset.ch;
        const hoverCls = target.dataset.cls || null;
        const chObj = book.chapterByKey.get(chKey);
        if (!chObj) { V.hideTip(); return; }
        const cs = chapterStats(chObj);
        const visDenom = visClasses.reduce((acc, c) => acc + (cs.counts[c] || 0), 0);
        const chHeading = chObj.label.startsWith("App") ? chObj.label : `Chapter ${chObj.label}`;
        let html = `<div class="t">${esc(chHeading)}${chObj.title ? ` — ${esc(chObj.title)}` : ""}${st.kind ? ` · ${esc(kindPlural(st.kind))}` : ""}</div>`;
        html += `<div class="row"><span>Formalizable covered</span><span><b>${fmtPct(cs.covered_of_formalizable_pct)} (${int(cs.covered)}/${int(cs.formalizable)})</b></span></div>`;
        if (cs.not_reusable > 0) {
          html += `<div class="row"><span>Not reusable</span><span>${fmtPct(cs.not_reusable_pct)} (${int(cs.not_reusable)}/${int(cs.total)})</span></div>`;
        }
        CLASSES.forEach((c) => {
          const n = cs.counts[c] || 0;
          if (!n) return;
          const pctStr = cs.total ? `${((100 * n) / cs.total).toFixed(1)}%` : "0%";
          const isHov = hoverCls === c;
          const labelSpan = `<span><span class="key${swatchCls(c)}" style="${swatchStyle(c)}"></span>${isHov ? `<b>${esc(c)}</b>` : esc(c)}</span>`;
          const valSpan = `<span>${isHov ? `<b>${int(n)} (${pctStr})</b>` : `${int(n)} (${pctStr})`}</span>`;
          html += `<div class="row">${labelSpan}${valSpan}</div>`;
        });
        if (!visDenom && cs.not_reusable > 0 && !includeNR) {
          html += `<div class="tip-sub">All ${int(cs.not_reusable)} items here are Not reusable (hidden by Formalizable only).</div>`;
        } else {
          html += `<div class="tip-sub">Click segment to filter · click label for full chapter</div>`;
        }
        V.showTip(html, ev.clientX, ev.clientY);
      });
      svgEl.addEventListener("mouseleave", () => V.hideTip());
      svgEl.addEventListener("click", (ev) => {
        const target = ev.target.closest("[data-ch]");
        if (!target) return;
        const chKey = target.dataset.ch;
        const cls = target.dataset.cls || null;
        if (st.ch === chKey && st.cls === cls) {
          st.ch = null;
          st.cls = null;
        } else {
          st.ch = chKey;
          st.cls = cls;
        }
        st.showAll = false;
        renderAll(true);
      });
    }

    // ---- Clickable Disposition Legend Pills -------------------------------------------------
    function renderLegend() {
      const subsetSummary = st.kind ? book.byKind[st.kind] : book.summary;
      const denom = subsetSummary.total || 1;
      const pills = CLASSES.filter((c) => (subsetSummary.counts[c] || 0) > 0).map((c) => {
        const n = subsetSummary.counts[c];
        const pct = ((100 * n) / denom).toFixed(1);
        const active = st.cls === c;
        const dimmed = st.scope === "formalizable" && isNR(c);
        const tip = [
          `${c}: ${int(n)} (${pct}% of ${st.kind ? kindPlural(st.kind).toLowerCase() : "all items"})`,
          !isNR(c) && subsetSummary.formalizable ? `${((100 * n) / subsetSummary.formalizable).toFixed(1)}% of formalizable` : "",
          dimmed ? "Hidden in chart by 'Formalizable only' toggle — click to show & filter Not reusable items." : "Click to filter table to this disposition.",
          CLASS_DESC[c],
        ];
        return `<button type="button" class="bk-legend-pill${dimmed ? " bk-legend-dim" : ""}" data-lcls="${esc(c)}" aria-pressed="${active}"${tipAttr(tip)}>` +
          `<span class="dot${swatchCls(c)}" style="${swatchStyle(c)}"></span>` +
          `${esc(c)} <span class="num">${int(n)}</span> <span class="muted num">(${pct}%)</span>` +
          `</button>`;
      }).join("");
      legendEl.innerHTML = pills;
      legendEl.querySelectorAll("button[data-lcls]").forEach((b) => {
        b.onclick = () => {
          const c = b.dataset.lcls;
          if (st.cls === c) {
            st.cls = null;
          } else {
            st.cls = c;
            if (isNR(c) && st.scope === "formalizable") {
              st.scope = "all";
              syncControls();
            }
          }
          st.showAll = false;
          renderAll(true);
        };
      });
    }

    // ---- Searchable, Filterable Item Table --------------------------------------------------
    function renderTable() {
      const tokens = st.q ? st.q.split(/\s+/).filter(Boolean) : [];
      const shown = book.rows.filter((r) => {
        if (st.scope === "formalizable" && isNR(r.cls)) return false;
        if (st.kind && r.kind !== st.kind) return false;
        if (st.ch != null && r.chKey !== st.ch) return false;
        if (st.cls && r.cls !== st.cls) return false;
        if (tokens.length && !tokens.every((t) => r.searchHay.includes(t))) return false;
        return true;
      });

      const chips = [];
      if (st.ch != null) {
        const chObj = book.chapterByKey.get(st.ch);
        const lbl = chObj ? (chObj.label.startsWith("App") ? chObj.label : `Ch. ${chObj.label}`) : `Ch. ${st.ch}`;
        chips.push(`<button type="button" class="bk-fchip" data-clear="ch" aria-label="Remove chapter filter">${esc(lbl)} ×</button>`);
      }
      if (st.kind) {
        chips.push(`<button type="button" class="bk-fchip" data-clear="kind" aria-label="Remove kind filter">${esc(kindPlural(st.kind))} ×</button>`);
      }
      if (st.cls) {
        chips.push(`<button type="button" class="bk-fchip" data-clear="cls" aria-label="Remove disposition filter">${esc(st.cls)} ×</button>`);
      }
      if (st.scope === "formalizable") {
        chips.push(`<button type="button" class="bk-fchip" data-clear="scope" aria-label="Include Not reusable items">Formalizable only ×</button>`);
      }
      if (st.q) {
        chips.push(`<button type="button" class="bk-fchip" data-clear="q" aria-label="Clear search query">“${esc(searchEl.value.trim())}” ×</button>`);
      }
      const hasAnyFilter = chips.length > 0;
      const PAGE_CAP = 60;
      const autoExpand = hasAnyFilter && shown.length <= 200;
      const visible = (st.showAll || autoExpand) ? shown : shown.slice(0, PAGE_CAP);
      const hiddenCount = shown.length - visible.length;

      let countText;
      if (hiddenCount > 0) {
        countText = shown.length === book.rows.length
          ? `<span class="num">Showing first <b>${int(visible.length)}</b> of ${int(book.rows.length)} items</span>`
          : `<span class="num">Showing first <b>${int(visible.length)}</b> of <b>${int(shown.length)}</b> matching (${int(book.rows.length)} total)</span>`;
      } else {
        countText = `<span class="num">Showing <b>${int(shown.length)}</b> of ${int(book.rows.length)} items</span>`;
      }
      activeFiltersEl.innerHTML = countText + chips.join("") +
        (hasAnyFilter ? `<button type="button" class="bk-clear-btn" data-clear="all">Reset filters</button>` : "");

      activeFiltersEl.querySelectorAll("[data-clear]").forEach((btn) => {
        btn.onclick = () => {
          const w = btn.dataset.clear;
          if (w === "ch") st.ch = null;
          else if (w === "kind") st.kind = null;
          else if (w === "cls") st.cls = null;
          else if (w === "scope") st.scope = "all";
          else if (w === "q") { st.q = ""; st.qRaw = ""; searchEl.value = ""; }
          else if (w === "all") {
            st.ch = null; st.kind = null; st.cls = null; st.scope = "all";
            st.q = ""; st.qRaw = ""; searchEl.value = "";
          }
          st.showAll = false;
          syncControls();
          renderAll(true);
        };
      });

      if (!shown.length) {
        rowsEl.innerHTML = `<div class="bk-rows-wrap"><p class="empty" style="padding:14px 12px;margin:0">No items match the current filters.</p></div>`;
        return;
      }

      const sigStore = new Map();
      let nextSigId = 0;
      const renderSigCard = (item) => {
        const [line, sig] = item.sigInfo;
        const modRel = item.mod.replace(/\./g, "/") + ".lean";
        const pg = PLAYGROUNDS[item.shortM];
        const acts = [
          `<a href="${safeHref(V.apiDecl(item.mod, item.full))}">API</a>`,
          `<a href="${safeHref("modules.html#m=" + encodeURIComponent(item.shortM))}">Module</a>`,
          `<a href="${safeHref(V.source(modRel, line || undefined))}">Source${line ? ` #L${int(line)}` : ""}</a>`,
          pg ? `<a href="${safeHref(V.siteUrl("playground/index.html#lab=" + encodeURIComponent(pg[0])))}">Playground</a>` : "",
          `<button type="button" class="ed-copy-btn" data-copy-mod="${esc(item.mod)}" data-copy-decl="${esc(item.full)}" title="Copy Lean #check and #print axioms snippet">Copy #check</button>`,
        ].filter(Boolean).join("");
        return `<div class="stmt-card">` +
          `<div class="stmt-head"><a class="stmt-name" href="${safeHref(V.apiDecl(item.mod, item.full))}"><code>${esc(item.full)}</code></a><span class="stmt-actions">${acts}</span></div>` +
          `<pre class="stmt-code">${highlightLean(sig)}</pre>` +
          `</div>`;
      };

      const bodyHtml = visible.map((r) => {
        const chObj = book.chapterByKey.get(r.chKey);
        const chTag = st.ch == null && r.chKey
          ? `<span class="bk-ch-tag">${esc(chObj && chObj.label.startsWith("App") ? chObj.label : `Ch. ${r.chKey}`)}</span>`
          : "";
        const locator = book.citationIndex ? (r.page === "—" ? "" : r.page) : (r.page ? `p. ${r.page}` : "");
        const pageTag = locator ? `<span class="muted small">${esc(locator)}</span>` : "";
        const itemHref = safeHref(V.source(r.sourcePath, r.line));
        const itemCell =
          `<div class="bk-item-head"><a href="${itemHref}"><b>${esc(r.id)}</b></a>${chTag}${pageTag}</div>` +
          (r.title ? `<div class="bk-item-title small">${esc(r.title)}</div>` : "");

        const showRaw = r.rawKind && r.rawKind.toLowerCase() !== r.kind.toLowerCase();
        const kindCell =
          `<span class="bk-kind-pill"${showRaw ? tipAttr(`Source sub-kind: ${r.rawKind}`) : ""}>` +
          `<span class="bk-kdot bk-k-${kindSlug(r.kind)}"></span>${esc(r.kind)}</span>` +
          (showRaw ? `<div class="bk-kind-raw">${esc(r.rawKind)}</div>` : "");

        const nr = isNR(r.cls);
        const splitStatus = r.status.length > 32 && r.status.toLowerCase() !== r.cls.toLowerCase();
        const pillLabel = splitStatus ? r.cls : r.status;
        const dispCell =
          `<span class="pill bk-disp-pill${nr ? " bk-pill-nr" : ""}"${tipAttr([r.cls, book.citationIndex ? "As recorded in the citation index." : CLASS_DESC[r.cls]])}>` +
          `<span class="dot${swatchCls(r.cls)}" style="${swatchStyle(r.cls)}"></span>${esc(pillLabel)}</span>` +
          (splitStatus ? `<div class="bk-status-detail">${esc(r.status)}</div>` : "");

        const resHtml = r.results.length
          ? `<div class="bk-results-links">${r.results.map((rid) =>
              `<a href="${safeHref("results.html#r=" + encodeURIComponent(rid))}">${esc(resultTitle.get(rid) || rid)}</a>`).join("")}</div>`
          : "";
        const resolvedRows = [];
        const seenResolved = new Set();
        const rowMods = [];
        const seenMods = new Set();
        const resolveDecl = (t) => {
          const hit = DECL_LINKS[`${book.key}:${r.id}:${t}`] || DECL_LINKS[t];
          if (!hit || !hit[0]) return null;
          const [mod, full] = hit;
          const fullName = full || t;
          const shortM = mod.replace(/^CslibFrontier\./, "");
          if (!seenMods.has(shortM)) {
            seenMods.add(shortM);
            rowMods.push(shortM);
          }
          const rk = `${mod}:${fullName}`;
          if (!seenResolved.has(rk)) {
            seenResolved.add(rk);
            resolvedRows.push({ raw: t, mod, shortM, full: fullName, sigInfo: DECL_SIGS[rk] || null });
          }
          return { mod, fullName, shortM };
        };
        const resolvedByIdx = r.theorems.map(resolveDecl);
        const renderDeclCode = (t, ti) => {
          const info = resolvedByIdx[ti];
          if (!info) return `<code>${esc(t)}</code>`;
          return `<a class="bk-decl-link" href="${safeHref(V.apiDecl(info.mod, info.fullName))}"${tipAttr(`${info.fullName}\nModule: ${info.shortM}`)}><code>${esc(t)}</code></a>`;
        };
        const declHtml = r.theorems.length
          ? `<div class="bk-decls">${r.theorems.slice(0, 5).map(renderDeclCode).join("")}` +
            (r.theorems.length > 5
              ? `<span class="muted small"${tipAttr(r.theorems.slice(5).join("\n"))}>+${int(r.theorems.length - 5)} more</span>`
              : "") +
            `</div>`
          : "";

        // Collect living-edition links: module explorer, verified playground, companion counterexamples.
        const edPills = [];
        rowMods.slice(0, 2).forEach((shortM) => {
          edPills.push(
            `<a class="bk-ed-pill" href="${safeHref("modules.html#m=" + encodeURIComponent(shortM))}"` +
            `${tipAttr(`Open ${shortM} in Module Explorer (dependencies, blast radius & results)`)}>` +
            `Module: <code>${esc(shortM.split(".").slice(-2).join("."))}</code></a>`
          );
        });
        if (rowMods.length > 2) {
          edPills.push(
            `<span class="muted small"${tipAttr(rowMods.slice(2).join("\n"))}>+${int(rowMods.length - 2)} modules</span>`
          );
        }
        const seenLabs = new Set();
        rowMods.forEach((shortM) => {
          const pg = PLAYGROUNDS[shortM];
          if (pg && !seenLabs.has(pg[0])) {
            seenLabs.add(pg[0]);
            edPills.push(
              `<a class="bk-ed-pill bk-ed-pg" href="${safeHref(V.siteUrl("playground/index.html#lab=" + encodeURIComponent(pg[0])))}"` +
              `${tipAttr(`Open interactive ${pg[1]} playground mirroring ${shortM}`)}>` +
              `▶ Playground: ${esc(pg[1])}</a>`
            );
          }
        });
        const rowCes = COUNTEREXAMPLES[`${book.key}:${r.id}`] || [];
        rowCes.slice(0, 2).forEach(([ceName, ceMod, ceLine]) => {
          const ceLeaf = ceName.split(".").pop();
          edPills.push(
            `<a class="bk-ed-pill bk-ed-ce" href="${safeHref(V.apiDecl("CslibFrontier." + ceMod, ceName))}"` +
            `${tipAttr(`Companion necessity counterexample: ${ceName}\nModule: ${ceMod}${ceLine ? `:${ceLine}` : ""}`)}>` +
            `⊘ Counterexample: <code>${esc(ceLeaf)}</code></a>`
          );
        });
        if (rowCes.length > 2) {
          edPills.push(
            `<span class="muted small"${tipAttr(rowCes.slice(2).map(([n, m]) => `${n} (${m})`).join("\n"))}>+${int(rowCes.length - 2)} counterexamples</span>`
          );
        }
        const edLinksHtml = edPills.length ? `<div class="bk-ed-links">${edPills.join("")}</div>` : "";

        const sigItems = resolvedRows.filter((item) => item.sigInfo && item.sigInfo[1]);
        let sigHtml = "";
        if (sigItems.length) {
          const sigId = String(nextSigId++);
          sigStore.set(sigId, sigItems);
          sigHtml =
            `<details class="bk-sig-details" data-sig-id="${sigId}">` +
            `<summary>Lean signature${sigItems.length > 1 ? `s (${int(sigItems.length)})` : ""}</summary>` +
            `<div class="stmt-list"></div></details>`;
        }

        let ratHtml = "";
        if (nr) {
          let ratText = r.rationale || "Classified as routine / not reusable in audit.";
          if (r.title && ratText.trim() === r.title.trim() && /routine/i.test(r.status)) {
            ratText = `Routine practice: ${ratText}`;
          }
          ratHtml = `<div class="bk-rationale-nr"><span class="bk-rationale-tag">Rationale</span>${esc(ratText)}</div>`;
        } else if (r.rationale) {
          ratHtml = `<div class="bk-rationale">${esc(r.rationale)}</div>`;
        }
        const detailHtml = (resHtml + declHtml + edLinksHtml + sigHtml + ratHtml) || `<span class="muted">—</span>`;

        return `<tr><td style="width:28%">${itemCell}</td><td style="width:12%">${kindCell}</td><td style="width:20%">${dispCell}</td><td class="small" style="width:40%">${detailHtml}</td></tr>`;
      }).join("");

      const moreHtml = hiddenCount > 0
        ? `<div class="bk-more-wrap"><button type="button" class="chip bk-show-all">Show all ${int(shown.length)} matching items (+${int(hiddenCount)} more)</button></div>`
        : "";

      rowsEl.innerHTML =
        `<div class="bk-rows-wrap"><table><thead><tr>` +
        `<th scope="col">Item</th><th scope="col">Kind</th><th scope="col">Disposition</th><th scope="col">${book.citationIndex ? "Lean links / Notes" : "Formalized as / Rationale"}</th>` +
        `</tr></thead><tbody>${bodyHtml}</tbody></table>${moreHtml}</div>`;

      const showAllBtn = rowsEl.querySelector(".bk-show-all");
      if (showAllBtn) {
        showAllBtn.onclick = () => {
          st.showAll = true;
          renderTable();
        };
      }
      rowsEl.querySelectorAll("details.bk-sig-details").forEach((det) => {
        det.addEventListener("toggle", () => {
          if (!det.open || det.dataset.rendered) return;
          const items = sigStore.get(det.dataset.sigId) || [];
          const list = det.querySelector(".stmt-list");
          if (!list) return;
          list.innerHTML = items.map(renderSigCard).join("");
          list.querySelectorAll("button.ed-copy-btn").forEach((btn) => {
            btn.onclick = () => V.copyLeanSnippet(btn, btn.dataset.copyMod, btn.dataset.copyDecl);
          });
          det.dataset.rendered = "1";
        });
      });
    }

    function renderAll(updateUrl = false) {
      if (!book.citationIndex) {
        renderChart();
        renderLegend();
      }
      renderTable();
      if (updateUrl) syncBookHash(book.key, st);
    }

    bookControllers.set(book.key, {
      st,
      applyParams(h) {
        st.mode = h.mode === "count" ? "count" : "pct";
        st.scope = h.scope === "formalizable" ? "formalizable" : "all";
        const wantKind = h.kind && KINDS.find((k) => k.toLowerCase() === h.kind.toLowerCase());
        st.kind = wantKind || null;
        st.ch = h.ch != null && h.ch !== "" && book.chapterByKey.has(h.ch) ? h.ch : null;
        const rawDisp = h.disp || h.cls || "";
        const wantCls = rawDisp && CLASSES.find((c) => c.toLowerCase() === rawDisp.toLowerCase());
        st.cls = wantCls || null;
        if (isNR(st.cls) && st.scope === "formalizable") st.scope = "all";
        st.qRaw = (h.q || "").trim();
        st.q = st.qRaw.toLowerCase();
        searchEl.value = st.qRaw;
        st.showAll = false;
        syncControls();
        renderAll(false);
      },
    });

    syncControls();
    renderAll(false);
  });

  // ---- URL-hash deep-linking (`#book=...&ch=...&disp=...&kind=...&q=...`) + hashchange ------
  function applyHash() {
    const h = V.getHash();
    const rawHash = location.hash.slice(1);
    if (rawHash === "scorecard" && scorecardRoot) {
      scorecardRoot.scrollIntoView({ behavior: "smooth", block: "start" });
      return;
    }
    let targetBook = h.book || (rawHash.startsWith("book-") ? rawHash.slice(5) : null);
    if (!targetBook && (h.q || h.disp || h.cls || h.kind || h.ch) && books.length) {
      targetBook = books[0].key;
    }
    if (!targetBook) return;
    const ctrl = bookControllers.get(targetBook);
    if (ctrl) ctrl.applyParams(h);
    if (document.getElementById(`book-${targetBook}`)) {
      setTimeout(() => jumpToBook(targetBook, false), 0);
    }
  }
  applyHash();
  window.addEventListener("hashchange", applyHash);
})();
