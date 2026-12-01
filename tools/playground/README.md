# Interactive CS Playgrounds

`tools/playground/` builds the self-contained interactive sandboxes served under `/playground/` on
the documentation site:

1. **3-Valued Bag SQL & Verified Rewrite Lab (`#lab=sql`)** — mirrors
   `CslibFrontier/Languages/SQL/{Truth,Value,Scalar,Expr,Typing,Query,QueryEquiv,QueryLaws,Simplify,JoinSize}.lean`
   and `guide/CslibFrontierGuide/SQL.lean`: Kleene three-valued predicates
   (`false < unknown < true`), bag multiplicities vs. `DISTINCT`, strict division errors,
   `Streaming.joinSize` equijoin counts, `Query.simplify`, and a small-table counterexample finder
   for unsound SQL rewrites.
2. **Karp Reduction & Witness Mapper (`#lab=reductions`)** — mirrors
   `CslibFrontier/Computability/Complexity/Problems/{ThreeSAT,IndependentSet,Clique,VertexCover,Graph}.lean`
   and `Turing.MultiTapeTM.{encBool,encNat,frame,encPair,encList}`: bidirectional witness mapping
   between 3-CNF assignments, `k`-cliques, `k`-independent sets, and `(|V| - k)`-vertex covers,
   plus an exact framed bit-length inspector.
3. **CDCL SAT Solver & Verified LRAT Certificate Stepper (`#lab=sat`)** — mirrors
   `CslibFrontier/Algorithms/Lean/CDCL/{System,Exec,Watched}.lean` and
   `CslibFrontier/Logics/Propositional/CNF/{LRAT,LRATFast,LRATFile}.lean`: DIMACS CDCL with 1-UIP
   clause learning, backjumping, certified clause deletions, model checking for SAT, and an
   independent step-by-step RUP-only LRAT checker (`CNF.checkLRUP`, using `checkLRATFast`'s
   `2v + b` literal-mark layout) with tamper controls for UNSAT.
4. **Count-Min Sketch & Join-Size Estimator (`#lab=streaming`)** — mirrors
   `CslibFrontier/DataStructure/CountMin/{Basic,Probability,LinearHash}.lean`,
   `CslibFrontier/Computability/Streaming/{Frequency,JoinSize}.lean`, and
   `guide/CslibFrontierGuide/Streaming.lean`: weighted insertion streams, GF(2) binary-matrix
   hashing (`indexedHash`), deterministic non-underestimation, `merge` homomorphicity
   (`run_append`), empirical vs. proved Markov tail bounds, and stream join-size estimation.
5. **Gale–Shapley Stable Matching Stepper (`#lab=matching`)** — mirrors
   `CslibFrontier/Algorithms/Lean/StableMatching/{Basic,DeferredAcceptance,ManyToOne}.lean` (with
   cross-links to `guide/CslibFrontierGuide/Matching.lean`): iterative rejection rounds preserving
   `Instance.Inv`, all `n²` blocking-pair checks, complete stable matching lattice comparison
   (`μ_P` vs. `μ_R`), and the tight `n² - n + 1` proposal bound.

## Execution model

The browser executes zero-dependency JavaScript mirrors of the Lean definitions (not WebAssembly
Lean). Every sandbox states this explicitly, links each operator and law directly to its
`doc-gen4` declaration page (`../CslibFrontier/...`) and Verso guide chapter, and provides both
copyable Lean code and self-contained Lean 4 Core excerpts that open in
`https://live.lean-lang.org/#code=...` for live kernel checking.

## Build and test

No third-party Python or npm packages are required (Python 3.11+ stdlib and Node.js `node:assert`):

```bash
# Build into an output directory (also writes search-index.json and checks all repo links)
python3 tools/playground/build.py --output tools/playground/_site

# Preview locally
python3 -m http.server --bind 127.0.0.1 --directory tools/playground/_site

# Run Python and Node.js differential test suites
python3 -B -m unittest discover -s tools/playground -p 'test_*.py'
node tools/playground/test_engines.cjs
```
