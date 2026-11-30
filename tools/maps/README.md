# CS Domain Maps (`tools/maps/`)

Interactive, dependency-free mathematical domain maps for `cslib-frontier`, complementing the
[Complexity Zoo](../class_inclusions/README.md) (`../class-inclusions/`), the
[codebase visualizations](../viz/README.md) (`../viz/`), the Guide (`../guide/`), and the
`doc-gen4` API documentation (`../`).

## Generated pages

Running `tools/maps/build.py` writes seven self-contained HTML pages (each embedding its JSON data
so pages work both on GitHub Pages and from local files), shared theme-aware assets
(`maps.css`, `maps.js`, sharing `localStorage("viz-theme")` with `tools/viz/`), and a unified
`search-index.json`:

| Page | Source of truth | What it shows |
|---|---|---|
| `index.html` | Aggregated map statistics | Domain Maps Hub with live summary tiles, entry cards into all maps and `../class-inclusions/`, and honesty/methodology notes |
| `reductions.html` | `CslibFrontier/Computability/{Complexity,PCP,MCSP}/` | Problem catalogue, completeness/hardness theorems, interactive reduction graph, BFS shortest-path finder, `enc_structure` binary layout inspector, and Guide links |
| `crypto.html` | `manual/programs-crypto-and-probability/assumptions.md`, `CslibFrontier/Crypto/`, `scripts/*_baseline.json` | All CI-checked cryptographic assumptions (`standard`, `novel`, `vocabulary`, locator-verification badges, deviations, compiled non-vacuity tests), bipartite section ↔ flagship graph, blast-radius / trust-base explorer, and verbatim advisory baseline gaps |
| `algorithms.html` | `CslibFrontier/{Algorithms,DataStructure}/`, `Computability/{Streaming,PropertyTesting,Distributed}/`, `references.bib`, `lakefile.toml` | Algorithms, data structures, sketches, property testers, and distributed protocols classified by execution model (Word RAM, executable Lean, `FreeM` query, streaming, testing, distributed, abstract) and domain, with resolved paper citations and compiled CLI badges (`cdcl`, `lrat_check`, `veripb_elab`, `pb_graph`) |
| `models.html` | `MODEL_SPECS` & `BRIDGE_SPECS` validated against `CslibFrontier/` | Live computation-model map succeeding frozen `manual/model-map.md`: live module and theorem counts, cost/encoding conventions, and build-verified simulation/equivalence bridges |
| `blueprints.html` | `ROADMAP.md`, `roadmap/*.md`, live `CslibFrontier/` subtrees | Ordered priority landmarks, optional mega-projects, active programs, major landed frontier subtrees, and searchable per-area roadmap directions linked to GitHub issues |
| `errata.html` | Every audit file in `results/*.md` | Searchable showcase of `Source issue` and `Covered, source corrected` textbook/draft defects uncovered during formalization, linked to audit rows, issue ledgers (`#4771`, `#4781`), corrected theorems, and test counterexamples |

## Building and testing locally

Requires only Python 3.11+ standard library (zero third-party packages), completing in under 15
seconds on the full repository:

```sh
# Build directly from the repository checkout (links to module API pages + commit-pinned #L lines):
python3 tools/maps/build.py --output tools/maps/_site

# Build with a doc-gen4 declaration index (exact ../CslibFrontier/<Mod>.html#<decl> anchors)
# and an optional exported results registry JSON:
python3 tools/maps/build.py \
  --output docbuild/.lake/build/doc/maps \
  --index docbuild/.lake/build/doc/declarations/declaration-data.bmp \
  --results-json tools/viz/_site/results.json

# Run unit and integration tests + JavaScript syntax checks:
python3 -B -m unittest discover -s tools/maps -p 'test_*.py'
for f in tools/maps/site/*.js; do node --check "$f"; done
```

## Guarantees and limitations

* **Build-time model & bridge check:** `models.py` checks that every listed primary module and
  every simulation/equivalence bridge theorem exists in the checked-out `CslibFrontier/` tree, and
  exits non-zero if a declaration is moved or removed.
* **Syntactic source extraction:** To run in a few seconds without compiling Lean, `reductions.py`,
  `crypto.py`, and `algorithms.py` scan Lean source text rather than elaborated `.olean`
  environments. Authoritative premise enforcement for cryptography remains in
  `scripts/check_hardness_assumptions.py`; reduction edges mined from a hardness proof's body are
  explicitly labeled `≤ₚ (in hardness proof)` and can be filtered out in the pathfinder.
* **Roadmap honesty:** Nearby module and theorem counts on `blueprints.html` indicate existing
  infrastructure in related subtrees, never completion of an open roadmap direction.
