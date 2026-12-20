# Word-RAM Algorithms Guide (`CslibFrontier/Algorithms/WordRAM/`)

Supplement to [AGENTS.md](../../../AGENTS.md), [policy/taste.md](../../../policy/taste.md),
[Computability/WordRAM/AGENTS.md](../../Computability/WordRAM/AGENTS.md), and
[DataStructure/AGENTS.md](../../DataStructure/AGENTS.md).

## Canonical Building Blocks (Reuse — Do Not Re-Implement Inline)

| Category | Modules | Key APIs / Endpoints |
|---|---|---|
| Number theory | [LinearSieve.lean](LinearSieve.lean) | Linear-time prime sieve (word-bounded `Nat` arithmetic lives in [Computability/WordRAM/AGENTS.md](../../Computability/WordRAM/AGENTS.md)) |
| Sorting & search | [MergeSort.lean](MergeSort.lean), [RadixSort.lean](RadixSort.lean), [CountingSort.lean](CountingSort.lean), [BinarySearch.lean](BinarySearch.lean), [Quickselect.lean](Quickselect.lean) | `mergeSortPerm`, `countingSortProg`, `realizes_countingSortProg`, `bisectCode`, `lowerBoundProgram` |
| Graphs & flows | [CSR.lean](CSR.lean), [DFS.lean](DFS.lean), [ResidualBfs.lean](ResidualBfs.lean), [EdmondsKarp.lean](EdmondsKarp.lean), [Kruskal.lean](Kruskal.lean), [Dijkstra/LogLinear.lean](Dijkstra/LogLinear.lean), [Dijkstra/Fibonacci.lean](Dijkstra/Fibonacci.lean) | `CSR.encode`, DFS/BFS/Edmonds–Karp, Kruskal over `DataStructure/DisjointSet/`, Dijkstra over `PriorityQueue/` |
| Strings & clauses | [ClauseCode.lean](ClauseCode.lean), [KMP.lean](KMP.lean), [ZFunction.lean](ZFunction.lean), [Manacher.lean](Manacher.lean), [SuffixArray.lean](SuffixArray.lean), [AhoCorasick.lean](AhoCorasick.lean) | `ClauseCode.{encodeClause,litCode}`, linear-time string/automaton routines |
| `Memory.Prog` exemplars | [Pass.lean](TreeDecomposition/CSP/Pass.lean), [Boruvka.lean](MinimumSpanningForest/GraphOps/Boruvka.lean), [CountingSort.lean](CountingSort.lean) | Structured `Memory.Prog` + `Realizes` realizations (for `RealizesBounded`, see [BitSlice.lean](../../DataStructure/Dictionary/WordRAM/BitPackedArrayProg/BitSlice.lean)) |
| Subquadratic / 3SUM | [UnrestrictedSubquad.lean](ThreeSum/UnrestrictedSubquad.lean), [Subquadratic.lean](ThreeSum/Decision/Subquadratic.lean) | `ThreeSum.Decision.exists_subquadratic_runs`; reuse `MergeSort.mergeSortPerm` instead of inline sorts |

## Authoring, Tactics & Granularity

- **Author in `Memory.Prog` + `Realizes`:** Prefer structured `Memory.Prog` programs with
  `realize` ([Realize.lean](../../Tactic/Realize.lean)) over raw `Code B r` with large `Fin r`
  register banks, and reuse `DataStructure/` (`DisjointSet`, `PriorityQueue`,
  `Memory/PackedRecord`) instead of inlining union-find, heaps, or sorts.
- **Tactics:** Use `fits`, `wram_omega`, `stride_omega`, `update_simp`, and `wram_exec`
  ([Computability/WordRAM/AGENTS.md](../../Computability/WordRAM/AGENTS.md)). Never put `[simp]`
  on step/transition tables or leave non-terminal bare `simp`.
- **Cohesive sizing:** Group a stage's definitions, execution spec, and width/time bounds into
  cohesive modules (~200–1,200 LOC). Avoid both per-lemma micro-file sprawl (empty re-export
  barrels or <100 LOC single-aspect shells) and >2,500 LOC monoliths; split along mathematical
  vs. machine-realization seams.
- **Shared leaves & import discipline:** Keep shared building blocks (such as
  [ClauseCode.lean](ClauseCode.lean), [MergeSort.lean](MergeSort.lean), and [CSR.lean](CSR.lean);
  check live fan-out with [check_hub_impact.py](../../../scripts/check_hub_impact.py)) lean, keep
  `public import`s minimal, demote proof-only imports to plain `import`, and avoid `import all`.
