#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Build the interactive CS playgrounds and their search index (stdlib only).

    python3 tools/playground/build.py [--output DIR] [--repo ROOT]

The build copies the zero-dependency playground assets, renders `index.html` with embedded
commit metadata, writes `search-index.json` for documentation-wide search, validates that every
referenced `CslibFrontier/` module and Verso guide chapter exists in the repository, and enforces
the `< 500 KB` total bundle budget.
"""

from __future__ import annotations

import argparse
import html
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ASSETS = HERE / "site"
DEFAULT_REPO = HERE.parents[1]
DEFAULT_REPO_URL = "https://github.com/cslib-community/cslib-frontier"
MAX_TOTAL_BYTES = 500_000

ASSET_FILES = (
    "playground.css",
    "lean_snippets.js",
    "sql.js",
    "reductions.js",
    "sat.js",
    "streaming.js",
    "matching.js",
    "playground.js",
)

LAB_CATALOG = (
    {
        "id": "sql",
        "tab": "3-Valued Bag SQL",
        "title": "3-Valued Bag SQL & Verified Rewrite Lab",
        "subtitle": "Kleene truth tables, NULL traps, bag joins, joinSize counts, and certified Query.simplify rewrites",
        "keywords": [
            "sql", "null", "kleene", "three-valued logic", "unknown", "bag semantics",
            "distinct", "join", "joinSize", "equijoin", "rewrite", "simplify", "union all",
            "counterexample", "Cslib.SQL",
        ],
        "presets": [
            ("emp-dept", "SQL Preset: emp ⋈ dept Equijoin Counting",
             "4 employees joined with 3 departments yielding 6 rows via Streaming.joinSize",
             ["sql", "joinSize", "equijoin", "emp", "dept", "null"]),
            ("null-trap", "SQL Preset: Kleene Excluded-Middle NULL Trap",
             "Why WHERE dept = 1 OR dept <> 1 drops NULL rows (Truth.unknown_sup_not_unknown)",
             ["sql", "kleene", "excluded middle", "unknown", "null"]),
            ("not-in-null", "SQL Preset: Three-Valued NOT IN with NULL",
             "Datum.inList_eq_ok: a single NULL in NOT IN turns non-matches into unknown",
             ["sql", "not in", "inList", "null", "unknown"]),
        ],
    },
    {
        "id": "reductions",
        "tab": "Karp Reductions",
        "title": "Karp Reduction, Witness Mapper & Bit-Encoding Inspector",
        "subtitle": "Interactive 3SAT → k-Clique ↔ IndependentSet → VertexCover gadget and framed TM bit strings",
        "keywords": [
            "np-completeness", "karp", "reduction", "3sat", "sat", "clique",
            "independent set", "vertex cover", "witness", "encPair", "encList", "encNat",
            "encCNF", "encGraph", "turing machine", "polynomial time",
        ],
        "presets": [
            ("karp-3sat", "Reduction Preset: Karp 3-Clause 3SAT to k-Clique",
             "Map satisfying assignments to k-cliques and (|V| - k)-vertex covers and back",
             ["3sat", "clique", "vertex cover", "karp", "gadget"]),
            ("unsat-2cnf", "Reduction Preset: Unsatisfiable CNF Clique Bound",
             "See why ω(G_Clique) < k and τ(G_IS) > |V| - k certify unsatisfiability",
             ["unsat", "clique number", "independent set", "vertex cover"]),
        ],
    },
    {
        "id": "sat",
        "tab": "CDCL & LRAT",
        "title": "CDCL SAT Solver & Verified LRAT Certificate Stepper",
        "subtitle": "Step through 1-UIP clause learning, backjumping, and independent LRUP/LRAT proof checking",
        "keywords": [
            "sat", "cdcl", "dpll", "lrat", "lrup", "rup", "resolution", "1-uip",
            "conflict analysis", "backjump", "pigeonhole", "tseitin", "coloring",
            "dimacs", "checkLRATFast", "checkLRUP", "certificate",
        ],
        "presets": [
            ("php-3-2", "SAT Preset: Pigeonhole Principle PHP(3, 2) LRAT Refutation",
             "Step through CDCL and tamper with RUP hints in the independent LRAT verifier",
             ["php", "pigeonhole", "lrat", "unsat", "cdcl"]),
            ("petersen-3col", "SAT Preset: Petersen Graph 3-Coloring",
             "Solve the 30-variable, 85-clause Petersen 3-coloring CNF and check its model",
             ["petersen", "3-coloring", "chromatic", "sat", "model"]),
            ("tseitin-k4", "SAT Preset: Odd-Charge Tseitin Parity on K₄",
             "Refute inconsistent mod-2 degree constraints on K₄ with RUP certificates",
             ["tseitin", "parity", "xor", "k4", "lrat", "unsat"]),
        ],
    },
    {
        "id": "streaming",
        "tab": "Count-Min Sketch",
        "title": "Count-Min Sketch & Stream Join-Size Estimator",
        "subtitle": "Two-universal GF(2) binary-matrix hashing, non-underestimation, merge homomorphism, and Markov bounds",
        "keywords": [
            "streaming", "sketch", "count-min", "frequency", "heavy hitters", "zipf",
            "universal hash", "indexedHash", "markov", "merge", "joinSize", "joinSketch",
            "CountMin",
        ],
        "presets": [
            ("zipfian", "Streaming Preset: Zipfian Heavy Hitters (GF(2) indexedHash)",
             "Compare point estimates against true frequencies and the proved (w·ε)^(-d) bound",
             ["count-min", "zipfian", "indexedHash", "markov", "epsilon", "delta"]),
            ("guide-fin4", "Streaming Preset: Guide Fin 4 Collision & Merge Example",
             "Exact 2×2 table from Streaming.lean showing absent-item overestimate and run_append",
             ["count-min", "guide", "merge", "collision", "run_append"]),
        ],
    },
    {
        "id": "matching",
        "tab": "Stable Matching",
        "title": "Gale–Shapley Deferred Acceptance & Stability Stepper",
        "subtitle": "Proposal/rejection rounds, n² blocking-pair matrix, proposer-optimality lattice, and tight n²−n+1 bound",
        "keywords": [
            "stable matching", "gale-shapley", "deferred acceptance", "blocking pair",
            "proposer-optimal", "receiver-optimal", "hospitals", "residents",
            "rural hospitals", "lattice", "matching", "StableMatching",
        ],
        "presets": [
            ("lattice-gap", "Matching Preset: Proposer- vs. Receiver-Optimal Lattice Gap",
             "Inspect every stable matching in a 4×4 market with opposing preferences",
             ["gale-shapley", "proposer-optimal", "receiver-optimal", "lattice"]),
            ("worst-case-proposals", "Matching Preset: Tight n² − n + 1 = 13 Proposals",
             "Extremal 4×4 instance attaining the exact Instance.proposals_le upper bound",
             ["gale-shapley", "proposals_le", "gusfield-irving", "bound"]),
        ],
    },
)

_API_LINK_RE = re.compile(r'apiLink\(\s*"(CslibFrontier/[A-Za-z0-9_/]+)"\s*,\s*"([^"]*)"')
_RULE_DECL_RE = re.compile(
    r'\btheorem:\s*"([^"]+)"\s*,\s*\n\s*module:\s*"(CslibFrontier/[A-Za-z0-9_/]+)"'
)
_MOD_FIELD_RE = re.compile(r'\bmodule:\s*"(CslibFrontier/[A-Za-z0-9_/]+)"')
_IMPORT_RE = re.compile(r'import\s+(CslibFrontier\.[A-Za-z0-9_.]+)')
_GUIDE_LINK_RE = re.compile(r'guideLink\(\s*"([A-Za-z0-9_/-]+)"')
_DOC_TITLE_RE = re.compile(r'^#doc\s+\(Manual\)\s+"([^"]+)"', re.MULTILINE)


def _safe_json(obj: object) -> str:
    """Serialize JSON safely for embedding in a `<script type="application/json">` tag."""
    return json.dumps(obj, separators=(",", ":")).replace("<", "\\u003c")


def _verso_slug(title: str) -> str:
    """Match Verso Manual's multi-page directory slug for ASCII chapter titles."""
    return re.sub(r"[^A-Za-z0-9]+", "-", title).strip("-") + "/"


def collect_guide_slugs(repo: Path) -> set[str]:
    """Return valid chapter slugs under `guide/CslibFrontierGuide/`."""
    slugs = {""}
    guide_dir = repo / "guide" / "CslibFrontierGuide"
    if not guide_dir.is_dir():
        return slugs
    for lean_file in sorted(guide_dir.glob("*.lean")):
        text = lean_file.read_text(encoding="utf-8")
        for m in _DOC_TITLE_RE.finditer(text):
            slugs.add(_verso_slug(m.group(1)))
    return slugs


def extract_referenced_targets(sources: dict[str, str]) -> tuple[set[str], set[str]]:
    """Extract `(module_rel_paths, guide_slugs)` referenced across JS source texts."""
    modules: set[str] = set()
    guides: set[str] = set()
    for text in sources.values():
        for m in _API_LINK_RE.finditer(text):
            modules.add(m.group(1) + ".lean")
        for m in _MOD_FIELD_RE.finditer(text):
            modules.add(m.group(1) + ".lean")
        for m in _IMPORT_RE.finditer(text):
            modules.add(m.group(1).replace(".", "/") + ".lean")
        for m in _GUIDE_LINK_RE.finditer(text):
            guides.add(m.group(1))
    return modules, guides


def validate_repo_links(repo: Path, sources: dict[str, str] | None = None) -> tuple[int, int]:
    """Verify every referenced `CslibFrontier/` module and Verso guide chapter exists in `repo`."""
    if sources is None:
        sources = {name: (ASSETS / name).read_text(encoding="utf-8")
                   for name in ASSET_FILES if name.endswith(".js")}
    modules, guides = extract_referenced_targets(sources)
    if not modules:
        raise ValueError("No CslibFrontier module links found in playground assets")

    missing_mods = sorted(rel for rel in modules if not (repo / rel).is_file())
    if missing_mods:
        raise FileNotFoundError(
            "Playground references missing Lean module(s): " + ", ".join(missing_mods)
        )

    # Also check each `apiLink(module, fullDecl)` names a declaration whose short identifier
    # appears in the target module (catches typos and renames without needing a Lake build).
    missing_decls: list[str] = []
    file_cache: dict[str, str] = {}
    for src_name, text in sources.items():
        pairs = [(m.group(1) + ".lean", m.group(2)) for m in _API_LINK_RE.finditer(text)]
        pairs += [(m.group(2) + ".lean", m.group(1)) for m in _RULE_DECL_RE.finditer(text)]
        for rel, decl in pairs:
            if not decl:
                continue
            short = decl.rsplit(".", 1)[-1]
            body = file_cache.setdefault(rel, (repo / rel).read_text(encoding="utf-8"))
            # Check for an actual declaration line (`def|theorem|lemma|abbrev|inductive|structure`).
            decl_pat = rf"\b(?:def|theorem|lemma|abbrev|inductive|structure|enc_structure)\s+(?:[A-Za-z0-9_.]+\.)?{re.escape(short)}\b"
            if not re.search(decl_pat, body):
                missing_decls.append(f"{src_name}: {decl} not declared in {rel}")
    if missing_decls:
        raise ValueError("Playground references missing declaration(s):\n  " +
                         "\n  ".join(missing_decls))

    known_guides = collect_guide_slugs(repo)
    if len(known_guides) > 1:
        missing_guides = sorted(g for g in guides if g not in known_guides)
        if missing_guides:
            raise FileNotFoundError(
                f"Playground references unknown guide slug(s): {missing_guides} "
                f"(known: {sorted(known_guides)})"
            )
    return len(modules), len(guides)


def git_head_info(repo: Path) -> tuple[str, int]:
    """Read `(sha, commit_unix_time)` from `repo`, falling back cleanly outside Git."""
    try:
        out = subprocess.check_output(
            ["git", "-C", str(repo), "log", "-1", "--format=%H %ct"],
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        sha, ts = out.split()
        return sha, int(ts)
    except Exception:
        return "main", 0


def build_search_index() -> list[dict[str, object]]:
    """Build root-relative `search-index.json` entries for the documentation site."""
    entries: list[dict[str, object]] = [
        {
            "title": "Interactive CS Playgrounds",
            "kind": "playground",
            "subtitle": "Hands-on sandboxes mirrored from formalized SQL, Karp reductions, CDCL/LRAT, Count-Min, and Gale–Shapley",
            "url": "playground/index.html",
            "keywords": ["playground", "interactive", "sandbox", "demo", "sql", "sat", "lrat",
                         "clique", "count-min", "stable matching"],
        }
    ]
    for lab in LAB_CATALOG:
        entries.append({
            "title": lab["title"],
            "kind": "playground",
            "subtitle": lab["subtitle"],
            "url": f"playground/index.html#lab={lab['id']}",
            "keywords": list(lab["keywords"]),
        })
        for preset_id, title, subtitle, kw in lab["presets"]:
            entries.append({
                "title": title,
                "kind": "playground",
                "subtitle": subtitle,
                "url": f"playground/index.html#lab={lab['id']}&preset={preset_id}",
                "keywords": list(kw),
            })
    return entries


def render_index_html(meta: dict[str, object]) -> str:
    """Render the single-page playground shell hosting all five labs."""
    tabs = []
    for idx, lab in enumerate(LAB_CATALOG, start=1):
        sel = "true" if idx == 1 else "false"
        tidx = "0" if idx == 1 else "-1"
        lid = html.escape(str(lab["id"]))
        lbl = html.escape(str(lab["tab"]))
        tabs.append(
            f'    <button class="lab-tab" type="button" role="tab" id="tab-{lid}" '
            f'data-lab="{lid}" aria-selected="{sel}" aria-controls="lab-panel" '
            f'tabindex="{tidx}"><span class="tab-num">0{idx}</span>{lbl}</button>'
        )
    tabs_html = "\n".join(tabs)
    scripts_html = "\n".join(
        f'<script src="{html.escape(name)}"></script>'
        for name in ASSET_FILES if name.endswith(".js")
    )
    return f"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>Interactive Playgrounds · cslib-frontier</title>
  <meta name="description" content="Hands-on computer science sandboxes mirrored from cslib-frontier's Lean 4 formalizations: 3-valued bag SQL, Karp reductions, CDCL/LRAT, Count-Min sketches, and Gale–Shapley stable matching.">
  <link rel="stylesheet" href="playground.css">
</head>
<body>
<header class="top">
  <div class="bar">
    <a class="brand" href="index.html">cslib-frontier · playgrounds</a>
    <nav aria-label="Site navigation">
      <a href="../api.html">API docs</a>
      <a href="../guide/">Guide</a>
      <a href="../viz/">Views</a>
      <a href="../class-inclusions/">Classes</a>
      <a href="index.html" aria-current="page">Playgrounds</a>
    </nav>
    <button class="theme-toggle" id="theme-toggle" type="button" aria-label="Switch light or dark theme">◐ Theme</button>
  </div>
</header>
<main>
  <h1>Interactive CS Playgrounds</h1>
  <p class="sub">Explore definitions, witnesses, counterexamples, and proof certificates from five
    formalized areas of <code>cslib-frontier</code> directly in your browser.</p>
  <aside class="honesty-note" aria-label="Execution model disclosure">
    <strong>What runs in your browser:</strong> these sandboxes execute a zero-dependency,
    differential-tested JavaScript mirror of the Lean 4 definitions (not Lean's kernel in the
    browser). Every operator and law links to its machine-checked declaration in
    <code>CslibFrontier/</code>, and every lab provides copyable Lean 4 code plus a self-contained
    excerpt that opens in <code>live.lean-lang.org</code> for live kernel verification.
  </aside>
  <div class="lab-tabs" role="tablist" aria-label="Interactive playgrounds">
{tabs_html}
  </div>
  <section id="lab-panel" role="tabpanel" aria-labelledby="tab-sql">
    <noscript><p class="callout callout-warn">Enable JavaScript to interact with the five sandboxes.</p></noscript>
  </section>
</main>
<footer class="page">
  <span id="build-stamp"></span>
  JavaScript mirrors are checked against the formalized rules by <code>tools/playground/test_engines.cjs</code>;
  the authoritative mathematical statements and proofs live in the linked <code>CslibFrontier</code> modules.
</footer>
<script id="playground-meta" type="application/json">{_safe_json(meta)}</script>
{scripts_html}
</body>
</html>
"""


def build(output: Path, repo: Path = DEFAULT_REPO, repo_url: str = DEFAULT_REPO_URL) -> dict[str, int]:
    """Build the complete playground site into `output` and return summary counts."""
    repo = repo.resolve()
    mod_count, guide_count = validate_repo_links(repo)
    sha, ts = git_head_info(repo)

    output.mkdir(parents=True, exist_ok=True)
    written: list[Path] = []

    for name in ASSET_FILES:
        src = ASSETS / name
        if not src.is_file():
            raise FileNotFoundError(f"Missing playground asset: {src}")
        dst = output / name
        shutil.copy2(src, dst)
        written.append(dst)

    meta = {
        "sha": sha,
        "time": ts,
        "repoUrl": repo_url.rstrip("/"),
        "apiRoot": "../",
        "guideRoot": "../guide/",
    }
    index_path = output / "index.html"
    index_path.write_text(render_index_html(meta), encoding="utf-8")
    written.append(index_path)

    search_entries = build_search_index()
    search_path = output / "search-index.json"
    search_path.write_text(json.dumps(search_entries, indent=2, ensure_ascii=False) + "\n",
                           encoding="utf-8")
    written.append(search_path)

    total_bytes = sum(p.stat().st_size for p in written)
    if total_bytes >= MAX_TOTAL_BYTES:
        raise ValueError(
            f"Playground bundle is {total_bytes} bytes, exceeding the {MAX_TOTAL_BYTES}-byte cap"
        )
    return {
        "files": len(written),
        "bytes": total_bytes,
        "modules_checked": mod_count,
        "guides_checked": guide_count,
        "search_entries": len(search_entries),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output",
        type=Path,
        default=HERE / "_site",
        help="directory to write the static playground bundle into (default: tools/playground/_site)",
    )
    parser.add_argument(
        "--repo",
        type=Path,
        default=DEFAULT_REPO,
        help="repository root used to verify CslibFrontier/ module links and commit metadata",
    )
    parser.add_argument(
        "--repo-url",
        default=DEFAULT_REPO_URL,
        help="public repository URL for commit links",
    )
    args = parser.parse_args(argv)
    stats = build(args.output, repo=args.repo, repo_url=args.repo_url)
    print(
        f"Built playground in {args.output} "
        f"({stats['files']} files, {stats['bytes']:,} bytes < {MAX_TOTAL_BYTES:,}; "
        f"verified {stats['modules_checked']} modules, {stats['guides_checked']} guide links, "
        f"{stats['search_entries']} search entries)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
