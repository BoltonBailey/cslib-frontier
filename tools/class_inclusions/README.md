# Complexity Zoo (interactive inclusion & separation atlas)

The daily **API documentation** workflow builds and publishes the interactive Complexity Zoo at
<https://www.cslib.io/cslib-frontier/class-inclusions/>, alongside the API docs, the guide, the
[codebase visualizations](../viz/README.md), the [domain maps](../maps/README.md), and the
[source statistics](../stats/README.md). Only runs on `main` deploy.

Each run generates `index.html`, `zoo.js`, and `search-index.json` directly from that run's
`doc-gen4` declaration index (`declarations/declaration-data.bmp`), with zero external Python or
JavaScript dependencies:

* **Four curated grids:** *Uniform classes* (34 classes from `L = SL`, `RL`, `BPL`, `NL` through
  `PCP[log,1]`, `NIPZK`/`NISZK`, `Σ₂ᵖ`/`Π₂ᵖ`, `⊕P`, `BQP`, `QMA`, `PP = PostBQP`, `P^PP = P^#P`,
  `PSPACE = IP`, `EXP`, `NEXP = MIP`, `EXPSPACE`), *Nonuniform Boolean circuits* (`AC⁰`, `AC⁰[2]`,
  `ACC⁰`, `TC⁰`, `Formula = NC¹`, `AC¹`, `NC²`, `P/poly`), *Total search (`TFNP`)* (`EOPL`, `SOPL`,
  `PLS`, `PPAD`, `PPADS`, `PPA`, `PPP`, `TFNP`), and *Algebraic & fine-grained* (`VP`, border `VP̄`,
  `VNP` with `VP ⊊ VNP`, plus formalized fine-grained `k`-SAT and `#k`-SAT hypothesis refutations
  with exact model scope and source-review disclosures).
* **Two-layer soundness guard with explicit witness chains.** Both library theorems and the
  `LITERATURE` / `CO_CLOSED` / `COMPLEMENT` tables are closed under shortest-path transitivity and
  outward non-inclusion propagation (`Z ⊄ Y` with `Z ⊆ A` and `B ⊆ Y` yields `A ⊄ B`). If the
  library proves anything the literature layer considers open or false, `build.py` exits non-zero
  and blocks publication.
* **Client-side exploration (`zoo.js`):** coupled SVG Hasse diagram (quotient transitive reduction,
  hover/click upward and downward cones), click-any-cell proof and literature derivation drawer,
  open-target and separation filters, class search, and deep-linkable URL hashes
  (`#tab=uniform&cell=L:PSPACE&filter=open-targets`).

## Building and testing locally

Requires only Python 3.11+ and a `doc-gen4` declaration index:

```sh
curl -fLo /tmp/declaration-data.bmp \
  https://www.cslib.io/cslib-frontier/declarations/declaration-data.bmp
python3 tools/class_inclusions/build.py --index /tmp/declaration-data.bmp
python3 -m unittest discover -s tools/class_inclusions -p 'test_*.py'
node --check tools/class_inclusions/zoo.js
```

This writes `tools/class_inclusions/_site/{index.html,zoo.js,search-index.json}`. API declaration
links are relative (`../CslibFrontier/...`) so they resolve when served inside the published site.
