# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Write the interactive pages: each embeds its data, so it works from Pages and from a file."""

from __future__ import annotations

import html
import json
from pathlib import Path
import shutil

import architecture as architecture_mod
import atlas as atlas_mod
import history as h
import quality as quality_mod
import site_data as sd
import style

HERE = Path(__file__).resolve().parent
ASSETS = HERE / "site"

_SHELL = """<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}</title>
<meta name="description" content="{description}">
<link rel="stylesheet" href="viz.css">
</head><body>
<main>
{body}
</main>
<script id="data" type="application/json">{data}</script>
<script src="viz.js"></script>
<script src="{script}"></script>
</body></html>
"""

_BODIES = {
    "index": ("Briefing", "Observatory briefing: what changed in cslib-frontier, exact source statistics, and growth charts.", """
<div class="eyebrow">Observatory</div>
<h1>cslib-frontier, at a glance</h1>
<p class="sub">How the library is growing and what changed lately, rebuilt nightly from <code>main</code>
together with the API documentation. Every tile links onward: explore
<a href="results.html">registered results</a>, <a href="textbooks.html">books</a>,
<a href="standards.html">standards</a>,
<a href="modules.html">modules</a>, <a href="areas.html">areas</a>,
<a href="architecture.html">architecture</a> and the
<a href="atlas.html">interactive atlas</a>.</p>
<div class="tiles" id="tiles"></div>
<div id="tokei-section"></div>
<h2 id="what-changed">What changed</h2>
<div class="controls"><div class="seg" id="window" role="group" aria-label="Time window">
<button type="button" data-days="1" aria-pressed="true">Last 24 hours</button>
<button type="button" data-days="7" aria-pressed="false">Last 7 days</button></div></div>
<p class="lede" id="lede"></p>
<div class="digest" id="digest"></div>
<h2 id="growth-section">Growth by area</h2>
<p class="sub">Library lines of code (not comments or blank) at the end of each UTC day across all
twelve top-level areas. Hover for values; click an area in the legend to hide or show it.</p>
<div class="card"><div id="growth"></div>
<p style="margin:10px 0 0"><button class="chip" id="growth-toggle" type="button">Show as table</button></p>
<div id="growth-table" hidden style="max-height:420px;overflow:auto;margin-top:10px"></div></div>
<h2 id="charts">Charts</h2>
<p class="sub">Each answers one question. Standard charts include a dark version and a CSV of the
data behind them; videos and 4K map posters are dark-only.</p>
<div id="gallery"></div>
"""),
    "modules": ("Modules", "Every module of cslib-frontier: docstring, headline declarations, dependencies, results and tests.", """
<div class="eyebrow">Explore</div>
<h1>Modules</h1>
<p class="sub">Every library module, with its docstring summary, headline theorems and definitions,
local import neighbourhood, blast radius, results resting on it, guide chapters and test suites.</p>
<div class="controls"><input type="search" id="q" placeholder="Search module names or docstrings, e.g. cook levin, wordram dfs, cbc mac" aria-label="Search modules" autofocus>
<select id="sort" aria-label="Sort by"></select></div>
<div class="controls"><div class="chips" id="areas"></div></div>
<p class="small" id="count"></p>
<div class="explorer"><div class="card list" id="list"></div><div class="card detail" id="detail"></div></div>
"""),
    "results": ("Results", "Statement-first explorer of every registered result in cslib-frontier: Lean signatures, citations, trust badges and dependency DAG.", """
<div class="eyebrow">Explore</div>
<h1>Registered results</h1>
<p class="sub">Every entry of the results registry (<code>CslibFrontierResults</code>): Lean theorem
signatures and docstrings, formatted citations, honest verification and model badges, matched
cryptographic assumptions, and its prerequisite and downstream result graph.</p>
<div class="controls"><input type="search" id="q" placeholder="Search titles, theorems, authors, bib keys, assumptions…" aria-label="Search results" autofocus>
<select id="area" aria-label="Library area"></select>
<select id="topic" aria-label="Topic"></select>
<select id="sort" aria-label="Sort by"></select></div>
<div class="controls"><div class="chips" id="badges" role="group" aria-label="Filter by assurance or model badge"></div></div>
<p class="small" id="count"></p>
<div class="explorer"><div class="card list" id="list"></div><div class="card detail" id="detail"></div></div>
"""),
    "textbooks": ("Books", "Source-pinned textbook coverage across definitions, theorems, lemmas, and exercises — including formalizable progress and non-reusable items.", """
<div class="eyebrow">Explore</div>
<h1>Textbook coverage</h1>
<p class="sub">Source-pinned audits under <code>results/</code> track every audited definition,
theorem, lemma, and exercise across each book. Headline percentages measure coverage out of
<em>formalizable</em> (in-scope) items, while explicitly accounting for items classified as
<strong>Not reusable</strong> (routine drills, prose remarks, or concrete illustrations) with
per-item rationales. Click any book, kind, or chapter to inspect its items and Lean API links.</p>
<div id="citation-indexes"></div>
<div id="scorecard"></div>
<div id="books"></div>
"""),
    "standards": ("Standards", "Source-pinned cryptographic standards explorer across IETF/IRTF-CFRG, NIST, and C2SP: Lean modules, test vectors, security games, reductions, and hardness assumptions.", """
<div class="eyebrow">Explore</div>
<h1>Cryptographic standards</h1>
<p class="sub">Source-pinned catalogs under <code>results/standards-*.md</code> map IETF/IRTF-CFRG,
NIST, and C2SP cryptographic specifications directly to verified <code>CslibFrontier</code> modules,
headline Lean declarations, test vectors, security games, reductions, and audited
<code>assumptions.md</code> entries. Filter by standards body or assurance badge, or inspect the
Spec-Author Review Guide below.</p>
<div class="tiles" id="tiles" style="margin-bottom:16px"></div>
<section id="trust-scorecard" class="card std-scorecard" aria-label="Crypto trust and spelling scorecard" hidden></section>
<div class="controls"><input type="search" id="q" placeholder="Search RFC, FIPS, C2SP, primitive, module, theorem, or assumption, e.g. ML-KEM, RFC 9497, FROST, DecisionModuleLWE…" aria-label="Search cryptographic standards" autofocus>
<select id="sort" aria-label="Sort by"></select></div>
<div class="controls"><div class="chips" id="bodies" role="group" aria-label="Filter by standards body"></div></div>
<div class="controls"><div class="chips" id="badges" role="group" aria-label="Filter by assurance badge"></div></div>
<p class="small" id="count"></p>
<div class="explorer"><div class="card list" id="list"></div><div class="card detail" id="detail"></div></div>
<div id="review-guide" style="margin-top:20px"></div>
"""),
    "areas": ("Areas", "Every top-level area of cslib-frontier: sub-areas, growth, headline results and hub modules.", """
<div class="eyebrow">Explore</div>
<h1>Areas</h1>
<p class="sub">One card per top-level area of <code>CslibFrontier/</code>, with its sub-area
breakdown, growth trend, registered results, and most rebuilt and most changed modules.</p>
<div class="controls"><div class="chips" id="area-jumps" aria-label="Jump to area"></div></div>
<div class="areas" id="areas"></div>
"""),
    "atlas": ("Atlas", "Interactive zoomable map of cslib-frontier: areas, sub-area territories, modules and import routes.", """
<div class="eyebrow">Explore</div>
<h1>Interactive atlas</h1>
<p class="sub">Every library module placed inside its sub-area province and area territory by
its imports. Drag to pan, scroll to zoom, search to highlight, hover for stats, and click any
module to inspect its direct import links and jump to its explorer or API page.</p>
<div class="controls atlas-controls">
  <input type="search" id="q" placeholder="Search modules or sub-areas, e.g. CookLevin, WordRAM, GameTheory/Auction…" aria-label="Search atlas">
  <label class="small atlas-label">Colour by <select id="color" aria-label="Colour modules by"></select></label>
  <button type="button" class="chip" id="arcs-toggle" aria-pressed="true">Import arcs</button>
  <button type="button" class="chip" id="fit-btn">Reset view</button>
  <span class="small num" id="stats"></span>
</div>
<div class="controls"><div class="chips" id="area-chips" aria-label="Filter or focus area"></div></div>
<div class="atlas-stage">
  <div class="card atlas-canvas-card">
    <canvas id="atlas-canvas" tabindex="0" aria-label="Interactive zoomable map of library modules"></canvas>
    <div class="atlas-zoom" role="group" aria-label="Zoom controls">
      <button type="button" id="zoom-in" aria-label="Zoom in" title="Zoom in (+)">+</button>
      <button type="button" id="zoom-out" aria-label="Zoom out" title="Zoom out (−)">−</button>
      <button type="button" id="zoom-reset" aria-label="Fit whole map" title="Fit whole map (0)">⊡</button>
    </div>
    <div class="atlas-scale" id="scale-legend"></div>
  </div>
  <aside class="card atlas-inspector" id="inspector" aria-live="polite"></aside>
</div>
"""),
}


_BODIES["prs"] = ("Pull requests", "Every pull request of cslib-frontier: when, where, how big and how long it waited.", """
<div class="eyebrow">Observatory</div>
<h1>Pull requests</h1>
<p class="sub">Every pull request, from GitHub, joined to its squash commit on <code>main</code> for
the areas it changed. Merged ones sit where they merged, in the lane of the library area with the
largest net code-line change; open and closed ones where they were opened. Hover for details; click
to open it on GitHub.</p>
<div class="tiles" id="tiles"></div>
<div class="controls" style="margin-top:16px"><input type="search" id="q" placeholder="Search titles, e.g. Cook-Levin, WordRAM, perf" aria-label="Search pull requests">
<span class="chips" id="kinds"></span><select id="author" aria-label="Author"></select><span class="small" id="stats"></span></div>
<div class="card" style="padding:8px"><canvas id="galaxy" aria-label="Pull requests over time by area"></canvas></div>
<div id="charts"></div>
<p class="small" style="margin-top:16px" id="data-note"></p>
""")


_BODIES["agents"] = ("Workers", "Recent worker IDs and their public GitHub accounts.", """
<div class="eyebrow">Observatory</div>
<h1>Worker activity</h1>
<p class="sub">Distinct worker IDs named in public GitHub work records. The total counts a worker
ID once even if it appears under more than one account.</p>
<div class="controls">
  <div class="seg" id="window" role="group" aria-label="Activity window">
    <button type="button" data-days="7" aria-pressed="true">Last 7 days</button>
    <button type="button" data-days="30" aria-pressed="false">Last 30 days</button>
  </div>
  <span class="small" id="as-of"></span>
</div>
<div class="tiles agent-tiles" id="tiles" aria-live="polite"></div>
<h2>GitHub accounts</h2>
<p class="sub">Each worker ID links to its latest matching record under that account in the
selected window.</p>
<div class="card agent-table" tabindex="0" role="region" aria-label="Worker IDs by GitHub account">
<table>
  <thead><tr><th scope="col">Account</th><th scope="col" class="r">Distinct IDs</th>
    <th scope="col" class="r">Records</th><th scope="col">Worker IDs</th></tr></thead>
  <tbody id="accounts"></tbody>
</table>
<p class="empty" id="empty" hidden>No worker IDs were found in this window.</p>
</div>
<details class="card agent-method">
  <summary>How activity is counted</summary>
  <p>A worker ID is active when it appears in a public issue, pull request, conversation comment,
  or submitted review during the window. The collector recognizes explicit worker ID fields,
  named worker claims, signatures, and author credits. The charts group records by creation or
  submission date in UTC. Edits to public records can change historical counts.</p>
  <p>Session-only disclosures, GitHub logins, and review aliases supply no worker ID. The count
  represents the IDs visible in the supported formats.</p>
  <a href="agent-activity.json">Download worker activity (JSON)</a>
</details>
""")

_BODIES["architecture"] = ("Architecture", "Interactive library architecture and cross-domain dependency map: 12-area layered dependency graph with Foundations upward-leak highlighting, fan-in/fan-out hub explorer, clickable cross-domain bridges, and #18835/#18890 monolith burn-down curve.", """
<div class="eyebrow">Explore</div>
<h1>Library architecture &amp; dependency map</h1>
<p class="sub">Cross-domain import architecture across all twelve top-level areas of
<code>CslibFrontier/</code> (excluding <code>CslibFrontier.Init</code>): layered area dependency
graph with <code>Foundations → Downstream</code> upward-leak highlighting matching
<code>scripts/check_foundations_layering.py</code>, clickable cross-domain bridges, fan-in/fan-out
unrestricted library reach (<code>history.reach</code>, matching <code>modules.html</code>; Lake 5
private imports narrow actual rebuilds in <code>check_hub_impact.py</code>), and daily monolith
burn-down alongside
<a href="https://github.com/cslib-community/cslib-frontier/issues/18835" target="_blank" rel="noopener">#18835</a>/<a href="https://github.com/cslib-community/cslib-frontier/issues/18890" target="_blank" rel="noopener">#18890</a> progress.</p>
<div class="tiles" id="arch-tiles"></div>
<h2 id="arch-dag-section">Top-level area dependency graph &amp; cross-domain bridges</h2>
<p class="sub">Areas are grouped into three architectural tiers. Arrows point from importing area to
imported area; dashed crimson arrows mark reverse-layering imports from <code>Foundations</code>
into downstream domains.</p>
<div class="controls" id="arch-dag-controls"></div>
<div class="card" id="arch-dag-wrap"></div>
<div class="card arch-bridge-panel" id="arch-bridge-panel"></div>
<h2 id="arch-burndown-section">Monolith burn-down &amp; #18835 / #18890 progress</h2>
<p class="sub">Daily counts of over-cap (<code>&gt; 2,000L</code>, matching
<code>scripts/check_hygiene.py --max-lines 2000</code>) and near-cap (<code>≥ 1,500L</code>)
library modules from first-parent history, paired with linked campaign progress since baseline
<code>913c03fc6f</code>.</p>
<div class="card" id="arch-burndown-body"></div>
<h2 id="arch-explorer-section">Hub, bridge, leak &amp; monolith explorer</h2>
<div class="controls">
  <div class="seg" id="arch-tabs" role="group" aria-label="Architecture drill-down view"></div>
  <select id="arch-area" aria-label="Filter by area"></select>
  <input type="search" id="arch-q" placeholder="Filter module, sub-area, or area…" aria-label="Filter table">
</div>
<p class="small" id="arch-count"></p>
<div class="card arch-table-wrap" id="arch-table"></div>
""")


_BODIES["quality"] = ("Quality", "Continuous 6-metric Quality Observatory for cslib-frontier: proof-body health, #18835 compression savings, grind & idiom density, leaf/hub topology, monoliths, and allowlist/tooling footprint.", """
<div class="eyebrow">Observatory</div>
<h1>Quality observatory</h1>
<p class="sub">Six continuous repository health metrics computed directly from <code>main</code>:
<code>scripts/proof_lengths.py</code> proof-body totals and quantiles,
<a href="https://github.com/cslib-community/cslib-frontier/issues/18835" target="_blank" rel="noopener">#18835</a>
campaign progress (plus repository-wide refactor context) since <code>913c03fc6f</code>,
comment/string-masked <code>grind</code> adoption and tactic-smell density, dependency topology
and hub reach (excluding <code>CslibFrontier.Init</code>), monoliths (≥1,500L / &gt;2,000L), and
allowlists &amp; <code>scripts/</code> footprint.</p>
<div class="tiles" id="qual-tiles"></div>
<h2 id="qual-campaign">#18835 Proof-compression progress</h2>
<p class="sub">First-parent refactor savings replayed with <code>scripts/proof_lengths.py</code>
(matching the <code>#18835</code> ledger methodology) against baseline <code>913c03fc6f</code>.</p>
<div class="card" id="qual-campaign-body"></div>
<h2 id="qual-areas">Health by area</h2>
<p class="sub">Click any column header to sort, or click <em>filter</em> on an area to inspect its
monoliths, hubs, longest proofs, and tactic-smell leads below.</p>
<div class="card qual-table-wrap" id="qual-areas-table"></div>
<h2 id="qual-explorer">Drill-down tables</h2>
<div class="controls">
  <div class="seg" id="qual-tabs" role="group" aria-label="Drill-down view"></div>
  <select id="qual-area" aria-label="Filter by area"></select>
  <input type="search" id="qual-q" placeholder="Filter module, path, or theorem…" aria-label="Filter table">
</div>
<p class="small" id="qual-count"></p>
<div class="card qual-table-wrap" id="qual-explorer-table"></div>
<h2 id="qual-tooling">Allowlists, baseline debt &amp; tooling footprint</h2>
<p class="sub">Live counts from <code>scripts/*_allowlist.txt</code>, <code>scripts/*_baseline.json</code>,
and repository tooling directories.</p>
<div class="qual-tool-grid" id="qual-tooling-grid"></div>
""")


def _json(obj) -> str:
    # Safe inside <script>: escaping "<" prevents both "</script>" and HTML5 "<!-- <script>" breakouts.
    return json.dumps(obj, separators=(",", ":")).replace("<", "\\u003c")


def build(out: Path, H: h.History, census, charts: list[dict], sections: list[str],
          repo_url: str, pr_recs: list[dict] | None = None,
          agents: dict | None = None, stats_data: dict | None = None) -> list[Path]:
    """Write every page, its static assets, and `search-index.json` into `out`."""
    out.mkdir(parents=True, exist_ok=True)
    for f in ASSETS.iterdir():
        if f.suffix in (".css", ".js"):
            shutil.copy(f, out / f.name)
    head = H.commits[-1]
    report = census[0] if census else None
    tokei = sd.tokei_summary(stats_data)
    meta = {
        "sha": head.sha, "time": head.time, "repoUrl": repo_url, "apiRoot": "../",
        "libRoot": "CslibFrontier", "areas": style.ALL_AREAS, "lean": bool(report),
        "prs": pr_recs is not None, "agents": agents is not None,
        "stats": tokei is not None,
    }
    audits_mod = __import__("audits")
    ctx = sd.repo_context(H)
    arch_burndown: list[dict] = []
    daily = sd.daily(
        H,
        on_snapshot=lambda day, commit, tree: arch_burndown.append(
            architecture_mod.monolith_burndown_row(H, day, commit, tree)
        ),
    )
    audit_rows, chapter_titles = audits_mod.load_with_chapters(H.repo)
    audit_daily = sd.audit_daily(H, daily["dates"])
    results = sd.results(H, census, audit_rows, ctx=ctx)
    modules = sd.modules(H, census, ctx=ctx, results_payload=results)
    atlas_data = atlas_mod.interactive_data(H, modules)
    avail_books = audits_mod.available_books(H.repo)
    books = [
        {
            "key": b.key,
            "title": b.title,
            "short_title": b.short_title,
            "path": b.path,
            "exercises_path": (
                b.exercises_path
                if (b.exercises_path and (H.repo / b.exercises_path).exists())
                else None
            ),
        }
        for b in avail_books
    ]
    audit_books = [
        {
            "key": b.key,
            "title": b.title,
            "short_title": b.short_title,
            "path": b.path,
            "bib_key": b.bib_key,
            "summary": audits_mod.summarize_stats(audit_rows.get(b.key, [])),
        }
        for b in avail_books
    ]
    titles = {r["id"]: r["title"] for r in results["results"]}
    changes = {"1": sd.changes(H, 1), "7": sd.changes(H, 7)}
    headline = {
        "theorems": None,
        "definitions": None,
        "unused_imports": None,
        "imports": None,
        "results": len(results["results"]) if results.get("registry") else None,
        "registry_source": results.get("registry_source", "none"),
    }
    if report:
        import lean_census as lc
        import plots_lean
        groups = {}
        for v in lc.summarize(report)["by_area"].values():
            for g, n in v.items():
                groups[g] = groups.get(g, 0) + n
        headline["theorems"] = groups.get("Theorems", 0)
        headline["definitions"] = groups.get("Definitions", 0)
        if "moduleGraph" in report:
            headline["imports"] = plots_lean.checked_imports(report)
            headline["unused_imports"] = sum(len(v) for v in plots_lean.unused_imports(report).values())
    # Compact area module summaries for `areas.html` (avoids embedding per-module docstrings twice).
    area_mod_fields = ["name", "area", "subarea", "code", "theorems", "definitions",
                       "reach", "depth", "commits", "unused"]
    m_col = {f: i for i, f in enumerate(modules["fields"])}
    area_modules = {
        "fields": area_mod_fields,
        "rows": [[r[m_col[f]] for f in area_mod_fields] for r in modules["rows"]],
        "lean": modules["lean"],
        "total": modules["total"],
    }
    area_results = {
        "results": [
            {"id": r["id"], "title": r["title"], "area": r["area"], "module": r["module"],
             "topic": r["topic"], "model": r["model"]}
            for r in results["results"]
        ],
    }
    textbooks = sd.textbooks(H, audit_rows, results, audit_daily, chapter_titles, ctx=ctx)
    standards_data = sd.standards(H, results, ctx=ctx)
    std_counts = standards_data["counts"]
    std_f_badges = std_counts.get("formalized_by_badge") or std_counts["by_badge"]
    headline["standards"] = std_counts.get("formalized", std_counts["total"])
    headline["standards_foundations"] = std_counts.get("foundations_only", 0)
    headline["standards_test_vectors"] = std_f_badges.get("Test Vectors", 0)
    headline["standards_security_proofs"] = std_f_badges.get("Security Proof", 0)
    quality_data = quality_mod.build_quality_observatory(H.repo, ref=head.sha)
    q_ph = quality_data["proof_health"]
    q_camp = quality_data["campaign_18835"]
    q_id = quality_data["idioms"]
    q_mo = quality_data["monoliths"]
    headline["quality_proof_lines"] = q_ph["total_proof_lines"]
    headline["quality_proof_median"] = q_ph["median"]
    headline["quality_proof_p95"] = q_ph["p95"]
    headline["quality_grind_pct"] = q_id["grind_file_pct"]
    headline["quality_monoliths_1500"] = q_mo["ge_1500_count"]
    headline["quality_monoliths_gt2000"] = q_mo["gt_2000_count"]
    headline["quality_campaign_saved"] = q_camp["campaign_tagged_saved"] if q_camp["available"] else None
    headline["quality_refactor_saved"] = q_camp["refactor_net_saved"] if q_camp["available"] else None
    arch_data = architecture_mod.build_architecture(H, burndown=arch_burndown)
    arch_s = arch_data["summary"]
    headline["arch_area_pairs"] = arch_s["area_edge_pairs"]
    headline["arch_upward_leaks"] = arch_s["upward_leak_count"]
    headline["arch_critical_hubs"] = arch_s["critical_hubs"]
    headline["arch_monoliths_gt_2000"] = arch_s["monoliths_gt_2000"]
    payloads = {
        "index": {
            "daily": daily,
            "rolling": sd.rolling(H),
            "audit_daily": {k: v for k, v in audit_daily.items() if "@" not in k},
            "audit_at": {k: v for k, v in audit_daily.items() if "@" in k},
            "audit_totals": {k: len(v) for k, v in audit_rows.items()},
            "audit_books": audit_books,
            "headline": headline,
            "tokei": tokei,
            "changes": changes,
            "census_changes": sd.census_changes(census[1], titles) if census else None,
            "charts": charts,
            "sections": sections,
            "lean": bool(report),
        },
        "modules": {
            "modules": modules,
            "results": [[r["id"], r["title"]] for r in results["results"]],
        },
        "results": {"results": results, "books": books},
        "textbooks": {
            "textbooks": textbooks,
            "results": {
                "results": [{"id": r["id"], "title": r["title"]} for r in results["results"]]
            },
            "daily": {"dates": daily["dates"]},
        },
        "standards": {"standards": standards_data},
        "areas": {
            "modules": area_modules,
            "daily": daily,
            "results": area_results,
            "changes": changes,
        },
        "atlas": {"atlas": atlas_data},
        "architecture": {"architecture": arch_data},
        "quality": {"quality": quality_data},
        "agents": {"activity": agents},
        "prs": {
            "prs": _pr_payload(pr_recs),
            "kinds": __import__("prs").KINDS,
            "charts": [c for c in charts if c["section"] == "Pull requests"],
        },
    }
    written = []
    for page, (title, description, body) in _BODIES.items():
        if (page == "prs" and pr_recs is None) or (page == "agents" and agents is None):
            continue
        payload = {"meta": meta, **payloads[page]}
        p = out / f"{page}.html"
        p.write_text(_SHELL.format(
            title=html.escape(f"{title} · cslib-frontier views" if page != "index"
                              else "cslib-frontier views"),
            description=html.escape(description), body=body.strip(), data=_json(payload),
            script=f"{page}.js"))
        written.append(p)
    sidx_path = out / "search-index.json"
    sidx_path.write_text(
        json.dumps(
            sd.search_index(
                meta, modules, results, audit_books, textbooks["citation_indexes"],
                standards_payload=standards_data,
                architecture_payload=arch_data,
                quality_payload=quality_data,
            ),
            separators=(",", ":"),
        )
    )
    written.append(sidx_path)
    return written


def _pr_payload(recs):
    """Columns for the galaxy: number, title, kind, state, opened, merged, author, added, deleted,
    files, reviews, commits, area, sub-area."""
    if recs is None:
        return None
    keys = ["n", "title", "kind", "state", "created", "merged", "author", "add", "del", "files",
            "reviews", "commits", "area", "sub"]
    return {"fields": keys, "rows": [[r[k] for k in keys] for r in recs if r["created"]]}
