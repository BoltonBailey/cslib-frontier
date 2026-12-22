# Codebase views

The **API documentation** workflow builds these views every three hours from the same checkout of
`main` as the API docs and publishes them at <https://www.cslib.io/cslib-frontier/viz/>, so the two
always describe the same commit; every page names it. Only the nightly run renders the two videos
and reads worker activity; the other runs republish the last ones. Nothing generated is committed. The
[Codebase visualizations](../../.github/workflows/viz.yml) workflow tests pull requests that
change this directory and uploads the built site as an artifact.

## Pages

Navigation separates **Explore** (mathematical content and structure) from **Observatory**
(project growth, pull requests, worker activity, and static charts), alongside sibling links to
the project homepage (`../`), the checked user guide (`../guide/`), complexity-class inclusions
(`../class-inclusions/`), and declaration search (`../search.html`).

### Explore

| Page | What it is for |
|---|---|
| `results.html` | **Result explorer.** Statement-first view of every registered result (`CslibFrontierResults`): Lean theorem signatures and docstrings with API and `#L<line>` source links, exact registry file/line link, formatted `references.bib` citations (DOI, arXiv, ePrint, URL, edition notes, and `../references.html#ref_<key>` links), honest verification/model/source-review/assumption badges with filter chips, bidirectional guide and test links, an interactive SVG prerequisite/downstream result DAG, textbook audit rows, and declaration dependency cones |
| `textbooks.html` | **Books.** Multi-book scorecard and per-book breakdowns across definitions, theorems, lemmas, and exercises — showing coverage out of formalizable items alongside explicit Not reusable rationales, interactive chapter charts, declaration API links, and URL-hash deep-linking (`#book=...&ch=...&disp=...&kind=...&q=...`) |
| `standards.html` | **Standards.** Source-pinned cryptographic standards explorer synced from `results/standards-*.md` across IETF/IRTF-CFRG, NIST, and C2SP: live five-check Crypto Trust & Spelling Scorecard (`Baseline Gaps`, `import all`, `Game Spelling`, `Negative Witnesses`, `Single-Def Vectors`), filter by standards body, assurance badge, or trust status, search by RFC/FIPS/primitive/module/declaration/assumption, inspect cross-linked `CslibFrontierResults` entries and `assumptions.md` rows, and follow the collapsible Spec-Author Review Guide (`#s=...&body=...&badge=...&trust=...&q=...`) |
| `modules.html` | **Module explorer.** Search all library modules by name or docstring; each shows its docstring summary, public headline theorems and definitions, an inline SVG local import neighbourhood graph, size, rebuild reach, depth, clickable lists of results stated in and resting on it, candidate unused imports and definitions, guide chapters, and test files |
| `areas.html` | **Areas.** One card for each of the twelve top-level areas of `CslibFrontier/` (`Computability`, `Foundations`, `Algorithms`, `Crypto`, `Logics`, `DataStructure`, `Probability`, `GameTheory`, `MachineLearning`, `Languages`, `Tactic`, `Privacy`), with sub-area breakdowns, growth trends, registered results, and hub modules |
| `architecture.html` | **Architecture.** Interactive 12-area layered dependency graph and 12×12 directed cross-area import matrix with `Foundations → Downstream` upward-leak highlighting (`scripts/check_foundations_layering.py`), clickable cross-domain bridge inspector, fan-in/fan-out unrestricted library-reach hub explorer (`history.reach`), and daily monolith burn-down (`> 2,000L` / `≥ 1,500L`) alongside `#18835`/`#18890` progress (`#tab=hubs\|bridges\|fanout\|leaks\|monoliths&from=...&to=...&area=...&q=...`) |
| `atlas.html` | **Interactive atlas.** Zoomable, pannable HTML5 `<canvas>` map of every module inside its sub-area province and area territory, with search highlighting, colour-by metric selector (`Area`, `LOC`, `Theorems`, `Commits`, `Import depth`, `Results`), toggleable import arcs, hover readouts, and click-to-inspect navigation |

### Observatory

| Page | What it is for |
|---|---|
| `index.html` | **Briefing.** Clickable headline tiles with 24-hour and 7-day deltas and daily sparklines; exact Tokei code/comment/blank/file breakdown across categories (when `tools/stats` data is present, with CSV/JSON links); 24-hour and 7-day change digest (largest changes, new, removed, grown, and shrunk modules, growth by area, night-over-night census and audit changes); interactive stacked area growth chart; and the chart gallery |
| `quality.html` | **Quality observatory.** Six continuous health metrics computed directly from `main`: `scripts/proof_lengths.py` proof-body totals and median/p95/max length, `#18835` linked campaign progress (separate from repository-wide refactor context) since `913c03fc6f`, comment/string-masked `grind` adoption and `erw`/`unfold`/`by_cases` density, `≤ 1`-importer leaf ratio and top fan-in hubs (excluding `CslibFrontier.Init`), monolith inventory (`≥ 1,500L` / `> 2,000L`), and allowlists / baseline JSON debt / `scripts/` footprint (`#tab=...&area=...&q=...`) |
| `prs.html` | **Pull requests.** Headline numbers (merged, last 7 days, time to merge, open now), an interactive galaxy of every pull request by time and area (with URL-hash filter persistence), and the PR charts |
| `agents.html` | **Workers.** Active public worker IDs in the last 7 and 30 days, daily trends, and GitHub accounts with links to evidence |

The Books page also displays searchable citation indexes, including Katz–Lindell. These list
items already cited in Lean. Coverage statistics use the audit inventories.

`pages.build` also writes a compact `search-index.json` (root-relative `viz/...` URLs for pages,
areas, books, and cryptographic standards) consumed by the site-wide search palette. Pages embed their data and
need no remote scripts, so they also work opened from disk. They share light/dark theme tokens
and `localStorage("viz-theme")` with `tools/stats/`, persist selection and filter state in the
URL hash, and work at phone width. Every chart in the gallery has a dark version and a CSV of
the data behind it.

## Charts

| View | Question it answers |
|---|---|
| `atlas` | How did the library take shape, and how did its parts come to depend on each other? (MP4: a map of areas and sub-areas, with comets for new imports) |
| `evolution` | How did the import graph grow, day by day? (MP4) |
| `lifetime-streams` | Which sub-areas grew when? (six-hourly streamgraph) |
| `growth-by-area` | Which areas drove the growth? |
| `declarations` | How many theorems and definitions exist, and how much code each costs |
| `lean-declarations` | What the library declares, exactly, by area and kind (Lean census) |
| `textbook-coverage` | How much of each audited textbook under `results/` is covered across definitions, theorems, lemmas, and exercises, plus non-reusable share and coverage over time |
| `churn` | Was a given day growth or rework? |
| `treemap` | Where is the code, and which parts change most? |
| `hotspots` | Which large modules keep changing? |
| `import-graph` | The whole module import graph today (4K poster) |
| `atlas-poster` | The atlas today (4K) |
| `pr-growth-vs-cleanup` | Does the project pause to consolidate? (new-result versus refactoring lines) |
| `pr-waterfall` | How long does work wait, and how much is in flight? (every PR, opened to merged) |
| `import-matrix` | Which sub-areas import which? |
| `change-coupling` | Which sub-areas change in the same commits? |
| `hubs` | How much of the library rebuilds when a module changes? |
| `result-cones` | What each registered result depends on inside the library (Lean census) |
| `load-bearing` | Which declarations the most others mention (Lean census) |
| `unused-definitions` | Which definitions nothing in the library mentions, with a CSV (Lean census) |
| `import-depth` | How long is the longest import chain, the floor on build time? |
| `cadence` | When does work land on `main`? |

## Building locally

Needs Python 3.11+, full Git history, Graphviz (`sfdp`; falls back deterministically when the
`sfdp` plugin is unavailable) and `ffmpeg`, plus the pinned packages:

```sh
python3 -m venv /tmp/viz-venv && /tmp/viz-venv/bin/pip install -r tools/viz/requirements.txt
/tmp/viz-venv/bin/python -m unittest discover -s tools/viz -p 'test_*.py'
/tmp/viz-venv/bin/python tools/viz/build.py              # everything, about 3 minutes cold
/tmp/viz-venv/bin/python tools/viz/build.py --only treemap hubs --no-video
# With the Lean census, from a checkout whose library is built at the same commit:
/tmp/viz-venv/bin/python tools/viz/build.py --lean-lib .lake/build/lib/lean
# Include exact Tokei counts explicitly (also auto-discovered from tools/stats/_site/data.json):
/tmp/viz-venv/bin/python tools/viz/build.py --no-video --stats-json tools/stats/_site/data.json
# When working on pages, reuse the census an earlier run wrote instead of recomputing it:
/tmp/viz-venv/bin/python tools/viz/build.py --only cadence --lean-census tools/viz/_site/lean-census.json
# Standalone read-only 6-metric Quality Observatory snapshot (stdlib only, no venv needed):
python3 -B tools/viz/quality.py --ref origin/main --summary --json /tmp/quality.json
# Standalone read-only architecture snapshot (stdlib only, no venv needed):
python3 -B tools/viz/architecture.py --ref origin/main --summary --json /tmp/architecture.json
```

Pull request views need metadata from GitHub: `--fetch-prs` reads it with the token in
`GITHUB_TOKEN` or `GH_TOKEN` (read-only; in CI the workflow's own token, with
`pull-requests: read`), and `--prs-json FILE` reuses the `prs.json` an earlier run wrote. With
`--prs-previous URL|FILE`, the fetch starts from that list and asks GitHub only for pull requests
updated since (newest first), a page or two instead of the whole history; the published
site's build passes the `prs.json` it published last. Without either, those views and the Pull
requests page are skipped.

Without `--lean-lib`, census charts are skipped, result entries and theorem signatures are read
directly from `CslibFrontierResults/` and `CslibFrontier/` source files (marking cones as
uncensused), and the result dependency DAG falls back to the transitively reduced module-import
graph.

Output goes to `tools/viz/_site/`: the pages, `search-index.json`, and per chart a PNG, a dark
PNG, an SVG (when <= 250 KB) and a CSV (videos are MP4). Serve the directory or open any `.html` file directly.

## Trust and assurance badges

`results.html` displays four independent assurance signals on every result, strictly following
[AGENTS.md](../../AGENTS.md):

1. **Kernel verification:** `0 sorry` (when the Lean census verifies zero `sorryAx` anywhere in
   the theorem's transitive dependency cone), `Contains sorryAx`, `Partial cone`, or
   `No .olean census` (on source-only builds).
2. **Formalization model:** `Executable Lean`, `Word RAM`, `FreeM Query`, `ProbComp / Crypto`,
   `Multi-tape TM`, `Circuit`, or `Mathematical`.
3. **Source-review status:** `Human source-checked`, `Outside-fleet agent check`,
   `Agent source-checked` (agent review is never presented as human review),
   `Recorded (locator verified)` (explicit source theorem and locator recorded in
   `CslibFrontierResults`), `Recorded (locator unverified)` (`unverified` theorem number or
   locator), or `Independent formulation`.
4. **Cryptographic assumptions:** matched entries from
   [`manual/programs-crypto-and-probability/assumptions.md`](../../manual/programs-crypto-and-probability/assumptions.md)
   with their `standard`, `novel`, or `vocabulary` classification and non-vacuity witness links.

## Worker activity

The nightly build uses `--fetch-agent-activity` with `--fetch-prs` and read access to public
issues and pull requests. It scans 30 days of issue and PR descriptions, conversation comments,
and submitted reviews. For a local rebuild without another GitHub fetch, pass
`--agent-activity-json tools/viz/_site/agent-activity.json` or use a copy of the published summary.
Add `--only cadence` for a quick rebuild of the pages and a single existing chart.

A worker ID is active in a window when an eligible public work record names it. Counts
deduplicate the same ID across repeated records and accounts. The account table shows each ID
with a link to its latest matching record under that login. Session IDs disclosed on their
own, coordinator-only labels, and review verdict aliases are excluded.

For a machine-readable disclosure, put `Worker ID: <identifier>` on its own line. The collector
also recognizes named worker claims, signatures, and author credits. The summary exports public
worker IDs and evidence links. It omits message bodies.

## What is counted

`history.py` replays first-parent history of `main` (merges count when they reach it). For each
commit touching a `.lean` file it records the new blob of each changed file; every blob is read
once with `git cat-file` and reduced to line counts, imports and declaration counts, cached in
`.cache/` by blob SHA. Paths and module names from before the `Complexity` → `CslibFrontier`
rename are rewritten to the current spelling, so a module keeps one identity across it.

These are **source-text** measures, chosen because they can be computed for every past commit
without elaborating it:

* *Lines of code* are non-blank lines outside comments; docstrings count as comments.
* *Declarations* are unindented `theorem`, `lemma`, `def`, `abbrev`, `instance`, `structure`,
  `inductive` and `class` headers, optionally after an attribute and modifiers. Declarations that
  commands or macros generate (`enc_structure`, `deriving`, structure projections) are not seen.
* *Imports* are the module header's `import` lines; the graphs use only imports between library
  modules, and leave out `CslibFrontier.Init`, which every module imports.

`tools/stats` provides exact daily Tokei line counts (code, comments, blanks, and files across
library, tests, results, and tooling); `build.py` ingests `tools/stats/_site/data.json` (or
`--stats-json`) into the Observatory briefing whenever available.

## The Lean census

`LeanDecls.lean` reads the built `.olean` files of every library module without importing them
(as `scripts/ParallelDefs.lean` does), and the constant and import headers of every module they
depend on. It reports each module's declarations by kind, which modules' constants its
declarations mention (so an import counts as used through Mathlib too), how many written
declarations mention each declaration, the definitions nothing mentions, and the dependency cone
of each result in the registry (`scripts/results_registry.py`) — including which other
registered results' headline theorems appear inside its cone (`depends_on_results`), from which
`site_data.py` computes the transitively reduced prerequisite and downstream result DAG.
`lean_census.py` compiles it with the workspace's own `lean` and `leanc`, cached by source hash.

Each documentation run fetches the previously published `lean-history.json`, adds the current commit
(one entry per UTC day) and publishes the result, failing rather than publishing a truncated
series if the fetch fails for any reason but a 404.

## How it fits together

* `history.py` replays git history; `audits.py` reads the textbook audits; `standards.py` reads
  the curated standards catalogs (`results/standards-*.md`) and `crypto_trust.py` computes the
  live five-check Crypto Trust & Spelling Scorecard (baseline gaps, `import all` hygiene, game
  spelling, negative-witness coverage, and single-definition vector correspondence) by reusing
  `scripts/check_*.py`; `repo_meta.py` reads
  Lean docstrings/signatures, `references.bib`, `CslibFrontierResults/`, `assumptions.md`,
  `guide/`, `CslibFrontierTests/`, and optional `docbuild/.lake/build/api-docs.db` (read-only);
  `lean_census.py` and `LeanDecls.lean` read the built library.
* `github_prs.py` fetches pull request metadata; `prs.py` joins each merged pull request to its
  squash commit (by the `(#N)` in its subject) for the areas it changed.
* `atlas.py` lays the library out as nested discs (areas, sub-areas, modules) for the static
  poster, growing MP4, and interactive `atlas.html`; `streams.py` draws the streamgraph.
* `architecture.py` computes the `architecture.html` layered 12-area dependency graph,
  `Foundations → Downstream` upward-leak list (`scripts/check_foundations_layering.py`),
  fan-in/fan-out hub and cross-domain bridge tables, daily monolith burn-down curve, and
  `#18835`/`#18890` progress (also runnable standalone as a CLI).
* `plots_*.py` and `evolution.py` draw the charts with Matplotlib and Pillow; `style.py` holds
  the twelve-area palette, the light and dark themes, and the CSV writer.
* `quality.py` computes the 6-metric Quality Observatory payload (`quality.html`) directly from
  `scripts/proof_lengths.py`, comment-masked `scripts/lean_source.py` scans, the module import
  graph, first-parent `#18835` refactor history, and `scripts/` allowlists/baselines, and also runs
  standalone as a read-only CLI snapshot generator.
* `site_data.py` computes the pages' data and `search-index.json`; `pages.py` writes the pages
  from `site/`.

## Adding a view

For a chart, write a function `(history: History, out: Path) -> list[Path]` that draws with
`style.theme()` and saves through `style.save` and `style.write_csv`; `build.py` calls it once
per theme. Add a `Chart` entry with the question it answers and how to read it, list it in the
table above, and test any new data logic in `test_viz.py`. For a page, add its data to
`site_data.py`, its body to `pages.py` and its script to `site/`. Use `style.py` and `viz.css`
for colours: areas take fixed palette slots (`--s1`..`--s12`, plus `--other`), and any view in
which arbitrary area colours meet labels its areas directly.
