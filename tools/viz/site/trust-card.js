// Reusable Per-Theorem Kernel-Trust Card component (zero dependencies; uses V from viz.js).
"use strict";

window.CsfTrustCard = (() => {
  const STANDARD_AXIOMS = new Set(["propext", "Classical.choice", "Quot.sound"]);

  function axiomBadgeSummary(ax) {
    if (!ax || ax.mode === "unverified") {
      return { text: "Axioms unverified", cls: "kt-pill-warn" };
    }
    if (ax.mode === "cone_sorry") {
      return { text: "⚠ sorryAx in cone", cls: "kt-pill-crit" };
    }
    if (ax.guarded) {
      const axs = ax.axioms || [];
      const allStd = axs.every((a) => STANDARD_AXIOMS.has(a));
      if (!allStd) {
        return { text: "⚠ Non-standard axiom (guarded)", cls: "kt-pill-crit" };
      }
      if (ax.axiom_free) {
        return { text: "✓ Axiom-free (guarded)", cls: "kt-pill-good" };
      }
      if (ax.choice_free) {
        return { text: "✓ Choice-free (guarded)", cls: "kt-pill-good" };
      }
      return { text: "✓ Standard axioms (guarded)", cls: "kt-pill-good" };
    }
    return { text: "✓ ≤ Standard 3 (check_axioms)", cls: "kt-pill-accent" };
  }

  function reviewBadge(reviewKey, reviewsMeta) {
    const info = (reviewsMeta && reviewsMeta[reviewKey]) || null;
    const label = info ? info.label : (reviewKey || "Recorded");
    if (reviewKey === "human") return { label, cls: "kt-pill-good" };
    if (reviewKey === "external_agent" || reviewKey === "agent") return { label, cls: "kt-pill-accent" };
    if (reviewKey === "recorded_unverified") return { label, cls: "kt-pill-warn" };
    return { label, cls: "" };
  }

  /** Render compact trust indicator pills suitable for embedding inside search list rows. */
  function renderCompactPills(entry, ctx) {
    const { esc, key } = V;
    const axBadge = axiomBadgeSummary(entry.axiom);
    const pills = [
      `<span class="kt-pill">${key(entry.area)}${esc(entry.area)}</span>`,
      `<span class="kt-pill ${axBadge.cls}">${esc(axBadge.text)}</span>`,
    ];
    if (entry.vectors && entry.vectors.length) {
      pills.push(`<span class="kt-pill kt-pill-good">Vectors (${entry.vectors.length})</span>`);
    }
    if (entry.nonvacuity && entry.nonvacuity.length) {
      pills.push(`<span class="kt-pill kt-pill-accent">Non-vacuity (${entry.nonvacuity.length})</span>`);
    }
    if (entry.counterexamples && entry.counterexamples.length) {
      pills.push(`<span class="kt-pill">Counterexample (${entry.counterexamples.length})</span>`);
    }
    if (entry.result_id) {
      const rb = reviewBadge(entry.review, ctx && ctx.reviews);
      pills.push(`<span class="kt-pill ${rb.cls}">${esc(rb.label)}</span>`);
    }
    return pills.join("");
  }

  /** Render a full Per-Theorem Kernel-Trust Card into `container` (HTML string or DOM mount). */
  function renderHtml(entry, ctx) {
    const { esc, highlightLean, key, modPath, apiDecl, apiRef, source } = V;
    const bib = (ctx && ctx.bib) || {};
    const reviews = (ctx && ctx.reviews) || {};
    const fullMod = entry.module ? `CslibFrontier.${entry.module}` : "";
    const lineNum = Number(entry.line) > 0 ? Math.trunc(Number(entry.line)) : 0;
    const srcHref = entry.module ? source(`${modPath(entry.module)}.lean`, lineNum || undefined) : "";
    const apiHref = fullMod ? apiDecl(fullMod, entry.name) : "";
    const modHref = entry.module ? `modules.html#m=${encodeURIComponent(entry.module)}` : "";
    const resHref = entry.result_id ? `results.html#r=${encodeURIComponent(entry.result_id)}` : "";

    const ax = entry.axiom || {};
    const axBadge = axiomBadgeSummary(ax);
    const rb = reviewBadge(entry.review, reviews);
    const revDesc = (reviews[entry.review] && reviews[entry.review].desc) || "";

    // 1. Axiom footprint panel
    let axiomBody = "";
    if (ax.mode === "cone_sorry") {
      axiomBody = `<p class="kt-note">Lean census reported <code>sorryAx</code> in this theorem's dependency cone.</p>`;
    } else if (ax.guarded) {
      const listHtml = ax.axioms.length
        ? ax.axioms.map((a) => `<span class="kt-pill"><code>${esc(a)}</code></span>`).join("")
        : `<span class="kt-pill kt-pill-good">∅ No axioms</span>`;
      const axLine = Number(ax.line) > 0 ? Math.trunc(Number(ax.line)) : 0;
      const guardHref = ax.file ? source(ax.file, axLine || undefined) : "";
      const guardLink = guardHref
        ? `<a href="${esc(guardHref)}"><code>${esc(ax.file)}${axLine ? `#L${axLine}` : ""}</code></a>`
        : "";
      axiomBody =
        `<div class="kt-pill-row">${listHtml}</div>` +
        `<div class="kt-note">Exact footprint checked by <code>#guard_msgs in #print axioms</code> at ${guardLink}.</div>`;
    } else if (ax.mode === "audit_ceiling") {
      const listHtml = (ax.axioms || []).map((a) => `<span class="kt-pill"><code>${esc(a)}</code></span>`).join("");
      const auditFile = ax.file || "scripts/CheckAxioms.lean";
      const auditHref = source(auditFile);
      axiomBody =
        `<div class="kt-pill-row">${listHtml}</div>` +
        `<div class="kt-note">Global kernel ceiling audited by <a href="${esc(auditHref)}"><code>${esc(auditFile)}</code></a> ` +
        `(at most the standard three axioms; zero <code>sorry</code>, custom <code>axiom</code>, or <code>native_decide</code>).</div>`;
    } else {
      axiomBody = `<div class="kt-note">No axiom guard recorded in this checkout.</div>`;
    }

    // 2. Primary-source check & citations panel
    let sourceItems = "";
    if (entry.sources && entry.sources.length) {
      sourceItems = `<ul class="kt-list">` + entry.sources.map((s) => {
        const bk = s[0] || "", thm = s[1] || "", loc = s[2] || "";
        const ref = bib[bk];
        const refHead = ref
          ? `<a href="${esc(apiRef(bk))}"><b>${esc(ref.authors || bk)}</b>${ref.year ? ` (${esc(ref.year)})` : ""}</a>` +
            (ref.title ? ` — ${esc(ref.title)}` : "")
          : `<code>${esc(bk || "citation")}</code>`;
        const details = [thm, loc].filter(Boolean).map(esc).join(" · ");
        return `<li><div>${refHead}</div>${details ? `<div class="kt-note">${details}</div>` : ""}</li>`;
      }).join("") + `</ul>`;
    } else if (entry.original) {
      sourceItems = `<div class="kt-note">Marked as original mathematics in <code>CslibFrontierResults</code>.</div>`;
    } else {
      sourceItems = `<div class="kt-note">No registered primary-source citation attached to this declaration.</div>`;
    }
    const reviewNoteHtml = entry.review_note
      ? `<div class="kt-note">${esc(entry.review_note)}</div>`
      : (revDesc ? `<div class="kt-note">${esc(revDesc)}</div>` : "");

    // 3. Official test-vector coverage panel
    let vecBody = "";
    if (entry.vectors && entry.vectors.length) {
      vecBody = `<ul class="kt-list">` + entry.vectors.map((v) => {
        const href = source(v.path);
        const modes = (v.modes || []).map((m) => `<span class="kt-pill"><code>${esc(m)}</code></span>`).join("");
        return `<li><a href="${esc(href)}"><code>${esc(v.path)}</code></a> ` +
          `<span class="kt-pill kt-pill-good">${esc(v.label || "Test vectors")}</span> ${modes}</li>`;
      }).join("") + `</ul>`;
    } else {
      vecBody = `<div class="kt-note">No official known-answer test-vector file linked to this module.</div>`;
    }

    // 4. Non-vacuity & tightness counterexample links panel
    const witnessRows = [];
    (entry.nonvacuity || []).forEach((w) => {
      witnessRows.push(
        `<li><a href="${esc(source(w.path))}"><code>${esc(w.path)}</code></a> ` +
        `<span class="kt-pill kt-pill-accent">${esc(w.label || "Non-vacuity")}</span></li>`
      );
    });
    (entry.counterexamples || []).forEach((w) => {
      witnessRows.push(
        `<li><a href="${esc(source(w.path))}"><code>${esc(w.path)}</code></a> ` +
        `<span class="kt-pill">${esc(w.label || "Counterexample")}</span></li>`
      );
    });
    const witnessBody = witnessRows.length
      ? `<ul class="kt-list">${witnessRows.join("")}</ul>`
      : `<div class="kt-note">No dedicated non-vacuity or tightness counterexample file linked to this module.</div>`;

    const copySnippet = fullMod ? `import ${fullMod}\n#check @${entry.name}` : `#check @${entry.name}`;
    const sigHtml = entry.sig
      ? `<pre class="kt-sig-box"><code>${highlightLean(entry.sig)}</code></pre>`
      : `<div class="kt-note">Exact type signature unavailable from source scan; open the linked Lean file.</div>`;

    return `
<article class="kt-card" data-entry-id="${esc(entry.id)}">
  <div class="kt-head">
    <div class="kt-eyebrow">
      <span class="kt-pill">${key(entry.area)}${esc(entry.area)}</span>
      <span class="kt-pill">${esc(entry.model || "Mathematical")}</span>
      ${entry.topic ? `<span class="kt-pill">${esc(entry.topic)}</span>` : ""}
      ${entry.result_id ? `<a class="kt-pill kt-pill-accent" href="${esc(resHref)}">Registered result</a>` : `<span class="kt-pill">${esc(entry.kind || "declaration")}</span>`}
    </div>
    <h2 class="kt-title">${esc(entry.title || entry.name)}</h2>
    <div class="kt-decl-row">
      <code class="kt-decl-name">${esc(entry.name)}</code>
      <div class="kt-actions">
        ${srcHref ? `<a class="kt-btn" href="${esc(srcHref)}">Source${lineNum ? ` #L${lineNum}` : ""}</a>` : ""}
        ${apiHref ? `<a class="kt-btn" href="${esc(apiHref)}">API docs</a>` : ""}
        ${modHref ? `<a class="kt-btn" href="${esc(modHref)}">Module</a>` : ""}
        <button type="button" class="kt-btn" data-copy-snippet="${esc(copySnippet)}">Copy #check</button>
      </div>
    </div>
    ${fullMod ? `<div class="kt-note">Module: <code>${esc(fullMod)}</code>${entry.registry_file ? ` · Registry: <a href="${esc(source(entry.registry_file, entry.registry_line || undefined))}"><code>${esc(entry.registry_file)}</code></a>` : ""}</div>` : ""}
  </div>

  <div>
    <div class="kt-panel-title" style="margin-bottom:6px">Lean declaration &amp; signature</div>
    ${sigHtml}
    ${entry.doc ? `<p class="kt-doc" style="margin-top:8px">${esc(entry.doc)}</p>` : ""}
  </div>

  <div class="kt-grid">
    <section class="kt-panel" aria-label="Verified axiom footprint">
      <div class="kt-panel-title">
        <span>Axiom footprint</span>
        <span class="kt-pill ${axBadge.cls}">${esc(axBadge.text)}</span>
      </div>
      ${axiomBody}
    </section>

    <section class="kt-panel" aria-label="Primary-source check status">
      <div class="kt-panel-title">
        <span>Primary-source check</span>
        <span class="kt-pill ${rb.cls}">${esc(rb.label)}</span>
      </div>
      ${sourceItems}
      ${reviewNoteHtml}
    </section>

    <section class="kt-panel" aria-label="Official test-vector coverage">
      <div class="kt-panel-title">
        <span>Official test vectors</span>
        <span class="kt-pill ${entry.vectors && entry.vectors.length ? "kt-pill-good" : ""}">${entry.vectors ? entry.vectors.length : 0} linked</span>
      </div>
      ${vecBody}
    </section>

    <section class="kt-panel" aria-label="Non-vacuity and counterexample witnesses">
      <div class="kt-panel-title">
        <span>Non-vacuity &amp; tightness</span>
        <span class="kt-pill ${witnessRows.length ? "kt-pill-accent" : ""}">${witnessRows.length} linked</span>
      </div>
      ${witnessBody}
    </section>
  </div>
</article>`;
  }

  function mount(container, entry, ctx) {
    container.innerHTML = renderHtml(entry, ctx);
    container.querySelectorAll("[data-copy-snippet]").forEach((btn) => {
      btn.onclick = async () => {
        const text = btn.getAttribute("data-copy-snippet") || "";
        try {
          await navigator.clipboard.writeText(text);
          const prev = btn.textContent;
          btn.textContent = "Copied";
          setTimeout(() => { btn.textContent = prev; }, 1400);
        } catch (e) {
          btn.textContent = "Copy unavailable";
        }
      };
    });
  }

  return { axiomBadgeSummary, reviewBadge, renderCompactPills, renderHtml, mount };
})();
