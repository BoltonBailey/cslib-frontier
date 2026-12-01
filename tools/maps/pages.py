# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Render the 7 Domain Maps HTML pages, copy assets, and emit `search-index.json`."""

from __future__ import annotations

import html
import json
import shutil
from pathlib import Path
from urllib.parse import quote

HERE = Path(__file__).resolve().parent
ASSETS = HERE / "site"

_SHELL = """<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}</title>
<meta name="description" content="{description}">
<link rel="stylesheet" href="maps.css">
</head><body>
<main>
{body}
</main>
<script id="data" type="application/json">{data}</script>
<script src="maps.js"></script>
<script src="{script}"></script>
</body></html>
"""

PAGES: dict[str, tuple[str, str, str]] = {
    "index": (
        "Overview",
        "Interactive domain maps of cslib-frontier: complexity classes, reductions, cryptography, algorithms, computation models, roadmap blueprints, and textbook errata.",
        """
<h1>CS domain maps</h1>
<p class="sub">Generated mathematical maps of <code>cslib-frontier</code>, rebuilt from the live
repository and <code>doc-gen4</code> index. Every node, edge and count distinguishes what the
library proves in Lean from cited literature assumptions, open roadmap goals and textbook audit
notes.</p>
<div class="tiles" id="tiles"></div>
<h2>Explore by domain</h2>
<div class="hub-grid" id="hub-cards"></div>
<h2>Methodology &amp; honesty notes</h2>
<div class="card small">
  <ul class="clean-list">
    <li><strong>Exact links:</strong> Declaration anchors point to the co-deployed
    <code>doc-gen4</code> API reference when built with <code>--index</code>, and every file link
    is pinned to the exact source commit and line number.</li>
    <li><strong>No overclaiming:</strong> Open roadmap directions in <a href="blueprints.html">Blueprints</a>
    show nearby landed module counts for orientation only—an issue stays open until its full target
    theorem lands. Advisory cryptographic baselines in <a href="crypto.html">Crypto</a> are surfaced
    verbatim alongside standard and novel assumptions.</li>
    <li><strong>Complexity Zoo:</strong> Class inclusions, transitive derivation chains, Hasse
    diagrams, algebraic <code>VP ⊊ VNP</code> and fine-grained <code>¬ETH</code> live at
    <a href="../class-inclusions/"><code>../class-inclusions/</code></a>.</li>
  </ul>
</div>
""",
    ),
    "reductions": (
        "Reductions",
        "Problem reduction pathfinder, completeness catalogue, and enc_structure binary encoding inspector.",
        """
<h1>Problem reductions &amp; encoding inspector</h1>
<p class="sub">Formalized decision, counting and search problems across
<code>CslibFrontier/Computability/Complexity/</code>, with proved many-one, logspace, parsimonious,
metric and Levin reductions plus <code>enc_structure</code> binary record layouts.</p>
<div class="tiles" id="tiles"></div>
<h2>Shortest reduction pathfinder</h2>
<div class="card pathfinder" id="pathfinder">
  <div class="controls" style="margin-bottom:10px">
    <label class="field-label">From <select id="from-prob" aria-label="Source problem"></select></label>
    <button type="button" class="chip" id="swap-btn" title="Swap source and target">⇄ Swap</button>
    <label class="field-label">To <select id="to-prob" aria-label="Target problem"></select></label>
    <label class="chip"><input type="checkbox" id="explicit-only"> Standalone theorems only</label>
  </div>
  <div id="path-result"></div>
</div>
<h2>Reduction graph</h2>
<p class="sub">Click any problem node to inspect its completeness theorems, incoming/outgoing
reductions and binary encoding; Shift-click a node (or use the pathfinder above) to set the target and trace a path.</p>
<div class="controls">
  <div class="chips" id="cls-chips"></div>
</div>
<div class="card graph-card"><div class="svg-scroll" id="red-graph"></div><p class="small muted" id="red-graph-note" style="margin:6px 0 0" hidden></p></div>
<div class="controls" style="margin-top:24px">
  <div class="seg" id="view-mode" role="group" aria-label="Inspector mode">
    <button type="button" data-mode="problems" aria-pressed="true">Problems &amp; completeness</button>
    <button type="button" data-mode="encodings" aria-pressed="false"><code>enc_structure</code> inspector</button>
  </div>
  <input type="search" id="q" placeholder="Search problems, encodings, fields, e.g. ThreeSAT, HamCycle, encGraph" aria-label="Search problems or encodings">
</div>
<p class="small" id="count"></p>
<div class="explorer"><div class="card list" id="list"></div><div class="card detail" id="detail"></div></div>
""",
    ),
    "crypto": (
        "Crypto",
        "Cryptographic assumptions inventory, flagship construction trust bases, blast-radius explorer, and advisory baselines.",
        """
<h1>Cryptographic assumptions &amp; security atlas</h1>
<p class="sub">Every assumption registered in the CI-enforced
<code>manual/programs-crypto-and-probability/assumptions.md</code> inventory, cross-referenced with
public security theorems in <code>CslibFrontier/Crypto/</code>, compiled non-vacuity witnesses, and
the advisory premise and reduction-witness baselines.</p>
<div class="tiles" id="tiles"></div>
<h2>Assumption families ↔ flagship constructions</h2>
<p class="sub">Click an assumption section on the left to filter its assumptions, or a flagship
construction on the right to inspect its complete trust base and reduction coverage.</p>
<div class="card graph-card"><div class="svg-scroll" id="crypto-graph"></div></div>
<div class="controls" style="margin-top:22px">
  <div class="seg" id="mode" role="group" aria-label="Explorer view">
    <button type="button" data-mode="assumptions" aria-pressed="true">Assumptions (blast radius)</button>
    <button type="button" data-mode="flagships" aria-pressed="false">Flagship constructions (trust base)</button>
    <button type="button" data-mode="baselines" aria-pressed="false">Advisory baselines</button>
  </div>
  <input type="search" id="q" placeholder="Search assumptions, schemes, citations, e.g. DDH, ModuleLWE, MLKEM, Schnorr" aria-label="Search cryptography atlas">
  <select id="section-sel" aria-label="Assumption section"></select>
  <select id="status-sel" aria-label="Status filter">
    <option value="">All statuses</option>
    <option value="standard">Standard</option>
    <option value="novel">Novel (library-specific)</option>
    <option value="vocabulary">Vocabulary</option>
    <option value="verified">Locator verified</option>
    <option value="unverified">Locator not verified</option>
    <option value="nonvac">Has non-vacuity test</option>
    <option value="no-nonvac">No non-vacuity test listed</option>
  </select>
</div>
<p class="small" id="count"></p>
<div class="explorer" id="explorer"><div class="card list" id="list"></div><div class="card detail" id="detail"></div></div>
<div id="baseline-panel" hidden></div>
""",
    ),
    "algorithms": (
        "Algorithms",
        "Algorithms, data structures, streaming sketches, property testers, and distributed protocols classified by execution model.",
        """
<h1>Algorithms &amp; data structures bound atlas</h1>
<p class="sub">Searchable catalogue across <code>Algorithms/</code>, <code>DataStructure/</code>,
<code>Computability/{Streaming,PropertyTesting,Distributed}/</code>, and compiled SAT/PB proof
tools, classified by machine model (running-time bounds require Word RAM or multi-tape TMs;
<code>TimeM</code> is banned), problem domain, and resolved <code>references.bib</code> citations.</p>
<div class="tiles" id="tiles"></div>
<h2>Compiled verification CLIs</h2>
<div class="cli-grid" id="cli-cards"></div>
<h2>Execution models</h2>
<div class="controls"><div class="chips" id="model-chips"></div></div>
<div class="controls">
  <input type="search" id="q" placeholder="Search algorithms, data structures, authors, e.g. Dijkstra, FusionTree, Karger, Paxos, CDCL" aria-label="Search algorithms and data structures">
  <select id="domain-sel" aria-label="Problem domain"></select>
  <select id="sort-sel" aria-label="Sort by">
    <option value="theorems">Most theorems</option>
    <option value="modules">Most modules</option>
    <option value="papers">Most cited papers</option>
    <option value="name">Name (A–Z)</option>
  </select>
  <label class="chip"><input type="checkbox" id="cli-only"> Has CLI</label>
</div>
<p class="small" id="count"></p>
<div class="explorer"><div class="card list" id="list"></div><div class="card detail" id="detail"></div></div>
""",
    ),
    "models": (
        "Models",
        "Live computation-model map of cslib-frontier with real module/theorem counts and verified simulation and equivalence bridges.",
        """
<h1>Live computation-model map</h1>
<p class="sub">Auto-generated successor to the frozen November 2026
<code>manual/model-map.md</code> survey: live module and declaration counts across the library's 13
core computation-model families, cost and encoding contracts, and verified simulation and
equivalence bridge theorems.</p>
<div class="tiles" id="tiles"></div>
<h2>Simulation &amp; equivalence network</h2>
<p class="sub">Solid double-headed edges mark proved bidirectional equivalences (e.g.
<code>DTIME ↔ RAMTIME</code>, Immerman–Vardi <code>FO(LFP) = P</code>, Immerman
<code>FO(TC) = NL</code>, Barrington <code>NC¹ = S₅-BP</code>); directed edges mark verified
simulations, inclusions and lower-bound transfers. Click any node or edge to inspect.</p>
<div class="card graph-card"><div class="svg-scroll" id="model-graph"></div></div>
<div class="controls" style="margin-top:22px">
  <input type="search" id="q" placeholder="Search models, cost measures, encodings, bridge theorems…" aria-label="Search models">
  <div class="chips" id="fam-chips"></div>
</div>
<div class="explorer"><div class="card list" id="list"></div><div class="card detail" id="detail"></div></div>
""",
    ),
    "blueprints": (
        "Blueprints",
        "Live roadmap blueprints: priority landmark theorems, optional mega-projects, active programs, and per-area directions cross-referenced with landed modules.",
        """
<h1>Live landmark blueprints &amp; roadmap</h1>
<p class="sub">Parsed from <code>ROADMAP.md</code> and <code>roadmap/*.md</code>, cross-referenced
with live module and public-theorem counts already landed in neighboring <code>CslibFrontier/</code>
subtrees. Roadmap entries remain open until their full machine-level target theorem lands.</p>
<div class="tiles" id="tiles"></div>
<h2>Priority landmark queue</h2>
<div class="bp-grid" id="landmarks"></div>
<h2>Major landed frontier subtrees</h2>
<p class="sub">Substantial developments already in <code>CslibFrontier/</code> (several feed open
priority milestones or follow-up programs).</p>
<div class="bp-grid" id="showcase"></div>
<h2>Optional mega-projects</h2>
<div class="bp-grid" id="optional"></div>
<h2>Active programs</h2>
<div class="card" id="programs"></div>
<h2>Open directions by area</h2>
<div class="controls">
  <div class="chips" id="area-chips"></div>
  <input type="search" id="q" placeholder="Search roadmap directions or #issue numbers, e.g. catalytic, LWE, #889, treewidth" aria-label="Search roadmap directions">
</div>
<p class="small" id="count"></p>
<div class="explorer"><div class="card list" id="list"></div><div class="card detail" id="detail"></div></div>
""",
    ),
    "errata": (
        "Errata",
        "Textbook and draft defects uncovered while formalizing complexity theory in Lean 4.",
        """
<h1>Textbook &amp; draft errata caught in Lean</h1>
<p class="sub">Every <code>Source issue</code> and <code>Covered, source corrected</code> entry from
the source-pinned audits under <code>results/</code>: sign errors, missing hypotheses, impossible
constants, and false printed corollaries uncovered during Lean 4 formalization, linked to exact
audit rows, tracking issues, corrected theorems, and formal counterexamples.</p>
<div class="tiles" id="tiles"></div>
<h2>By audited source</h2>
<div class="bp-grid" id="book-cards"></div>
<div class="controls" style="margin-top:20px">
  <input type="search" id="q" placeholder="Search errata, theorems, chapters, e.g. Chernoff, Cheeger, Fourier, coNP, 19.13" aria-label="Search textbook errata">
  <select id="book-sel" aria-label="Source book"></select>
  <select id="disp-sel" aria-label="Disposition">
    <option value="">All dispositions</option>
    <option value="Covered, source corrected">Covered (corrected in Lean)</option>
    <option value="Source issue">Source issue (open / partial)</option>
    <option value="counterexample">Has test / counterexample</option>
  </select>
  <select id="kind-sel" aria-label="Defect category"></select>
</div>
<p class="small" id="count"></p>
<div class="explorer"><div class="card list" id="list"></div><div class="card detail" id="detail"></div></div>
""",
    ),
}


def _safe_json(obj) -> str:
    return json.dumps(obj, separators=(",", ":"), ensure_ascii=False).replace("<", "\\u003c")


def build_search_index(red: dict, cry: dict, alg: dict, mod: dict, bp: dict, err: dict) -> list[dict]:
    """Build compact root-relative `maps/search-index.json` (`[{title, kind, subtitle, url, keywords}]`)."""
    items: list[dict] = []

    def add(title: str, kind: str, subtitle: str, url: str, keywords: str) -> None:
        items.append({
            "title": title,
            "kind": kind,
            "subtitle": subtitle[:180],
            "url": url,
            "keywords": keywords[:260],
        })

    def qfrag(val: object) -> str:
        return quote(str(val), safe="")

    # Problems & key encodings
    for p in red["problems"]:
        cls = ", ".join(p["classes"][:3]) or "Reduction node"
        add(p["id"], "problem", f"{cls} · {p['title']}",
            f"maps/reductions.html#prob={qfrag(p['id'])}",
            f"{p['id']} {cls} {p['encoding']} {p['module']}")
    for enc in red["encodings"]:
        fnames = ", ".join(f["name"] for f in enc["fields"][:5])
        add(enc["name"], "encoding", f"enc_structure for {enc['struct']} ({fnames})",
            f"maps/reductions.html#mode=encodings&enc={qfrag(enc['name'])}",
            f"{enc['name']} {enc['struct']} {fnames} {enc['doc']}")

    # Crypto assumptions & flagships
    for f in cry["flagships"]:
        add(f["name"], "crypto-scheme",
            f"{f['desc']} · {len(f['assumptions'])} assumptions, {f['theoremCount']} theorems",
            f"maps/crypto.html#mode=flagships&id={qfrag(f['id'])}",
            f"{f['name']} {f['desc']} {' '.join(f['assumptions'][:10])}")
    for a in cry["assumptions"]:
        add(a["id"], "crypto-assumption",
            f"{a['status']} · {a['section']} ({a['theoremCount']} theorems)",
            f"maps/crypto.html#mode=assumptions&id={qfrag(a['id'])}",
            f"{a['id']} {a['status']} {a['section']} {' '.join(a['citations'])}")

    # Algorithms & data structures
    for e in alg["entries"]:
        cli_tag = f" · CLI: {e['cli']['exe']}" if e["cli"] else ""
        add(e["title"], "algorithm",
            f"{e['model']}{cli_tag} · {e['modules']} modules, {e['theorems']} theorems",
            f"maps/algorithms.html#id={qfrag(e['id'])}",
            f"{e['name']} {e['title']} {e['model']} {e['domain']} {' '.join(e['citations'])}")

    # Computation models
    for m in mod["models"]:
        add(m["name"], "model",
            f"{m['family']} · {m['modules']} modules, {m['theorems']} theorems · {m['classes']}",
            f"maps/models.html#id={qfrag(m['id'])}",
            f"{m['name']} {m['family']} {m['costModel']} {m['classes']}")

    # Landmarks & programs
    for lm in bp["landmarks"]:
        iss = " ".join(f"#{i}" for i in lm["issues"])
        add(f"Landmark #{lm['rank']}: {lm['title']}", "blueprint",
            f"Priority roadmap landmark ({iss}) · {lm['modules']} related modules",
            f"maps/blueprints.html#landmark={qfrag(lm['rank'])}",
            f"{lm['title']} {iss} {lm.get('scope', '')}")
    for p in bp["programs"]:
        iss = " ".join(f"#{i}" for i in p["issues"])
        add(p["name"], "blueprint", f"Roadmap program ({iss}) · {p['desc']}",
            "maps/blueprints.html#programs",
            f"{p['name']} {p['desc']} {iss}")

    # Textbook errata
    for er in err["entries"]:
        add(f"{er['bookTitle']}: {er['id']} ({er['itemTitle']})", "errata",
            f"{er['disposition']} · {er['defectKind']}",
            f"maps/errata.html#id={qfrag(er['book'] + ':' + er['id'])}",
            f"{er['id']} {er['itemTitle']} {er['defectKind']} {' '.join(t['name'] for t in er['theorems'])}")

    return items


def write_site(out: Path, meta: dict, red: dict, cry: dict, alg: dict, mod: dict,
               bp: dict, err: dict) -> list[Path]:
    """Write all 7 HTML pages, static `.css`/`.js` assets, and `search-index.json` into `out`."""
    out.mkdir(parents=True, exist_ok=True)
    written: list[Path] = []
    for asset in sorted(ASSETS.iterdir()):
        if asset.suffix in (".css", ".js"):
            dst = out / asset.name
            shutil.copyfile(asset, dst)
            written.append(dst)

    hub_payload = {
        "reductions": red["stats"],
        "crypto": cry["stats"],
        "algorithms": alg["stats"],
        "models": mod["stats"],
        "blueprints": bp["stats"],
        "errata": err["stats"],
    }
    payloads = {
        "index": hub_payload,
        "reductions": red,
        "crypto": cry,
        "algorithms": alg,
        "models": mod,
        "blueprints": bp,
        "errata": err,
    }

    for slug, (nav_label, description, body) in PAGES.items():
        title = ("CS domain maps · cslib-frontier" if slug == "index"
                 else f"{nav_label} · cslib-frontier maps")
        page_path = out / f"{slug}.html"
        page_path.write_text(
            _SHELL.format(
                title=html.escape(title),
                description=html.escape(description),
                body=body.strip(),
                data=_safe_json({"meta": meta, **payloads[slug]}),
                script=f"{slug}.js",
            ),
            encoding="utf-8",
        )
        written.append(page_path)

    search_entries = build_search_index(red, cry, alg, mod, bp, err)
    s_path = out / "search-index.json"
    s_path.write_text(json.dumps(search_entries, ensure_ascii=False, separators=(",", ":")) + "\n",
                      encoding="utf-8")
    written.append(s_path)
    return written
