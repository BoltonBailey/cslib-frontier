# Algorithms Guide (`CslibFrontier/Algorithms/`)

Supplement to [AGENTS.md](../../AGENTS.md), [statements.md](../../policy/statements.md),
[taste.md](../../policy/taste.md), and [canonical-spines.md](../../manual/canonical-spines.md).
For Word-RAM building blocks and `Memory.Prog` idioms, read [WordRAM/AGENTS.md](WordRAM/AGENTS.md)
and [Computability/WordRAM/AGENTS.md](../Computability/WordRAM/AGENTS.md).

## Canonical Spines

| Sub-area | Modules | Key APIs / Headline Results |
|---|---|---|
| Word-RAM graph & flow | [WordRAM/AGENTS.md](WordRAM/AGENTS.md), [DFS.lean](WordRAM/DFS.lean), [DFS/Programs.lean](WordRAM/DFS/Programs.lean), [Fibonacci.lean](WordRAM/Dijkstra/Fibonacci.lean), [CostScalingMinCostFlow.lean](WordRAM/CostScalingMinCostFlow.lean) | `topoProgram`, `sccProgram`, `computesListInTime_sccProgram`, `fibonacciStatement`, cost-scaling min-cost flow |
| Pure/functional algorithms | [Submodular/Basic.lean](Lean/Submodular/Basic.lean), [BipartiteMatching.lean](Lean/MaxFlow/BipartiteMatching.lean), [Earley.lean](Lean/Parsing/Earley.lean), [ChordalColoring/Basic.lean](Lean/ChordalColoring/Basic.lean) | `IsSubmodular`, `isMatching_flowToMatching`, `simulates_cykSchema_buEarleySchema`, `IsChordal.chromaticNumber_eq_cliqueNum` |
| Statistical & spectral recovery | [EigenvectorPolyTime.lean](PlantedClique/EigenvectorPolyTime.lean), [Final.lean](CommunityDetection/Final.lean) | `searchProblem_eigenvector_hasPPTSolver`, `searchProblem_recoverSpectral_failure_le` |
| Optimization & LP | [NesterovAGD.lean](Optimization/FirstOrder/NesterovAGD.lean), [StronglyPolynomialLP.lean](LinearProgramming/StronglyPolynomial/StronglyPolynomialLP.lean), [MinorCompressor.lean](LinearProgramming/StronglyPolynomial/MinorCompressor.lean), [RAM.lean](LinearProgramming/StronglyPolynomial/RAM.lean) | `nesterovSCAGD_linear_rate`, query-bounded rational LP (`stronglyPolyFeasibility_spec`, `stronglyPolyOptimization`), minor compression, and `RAM.lean` specs (executable RAM solver open under `#18393`) |
| Fine-grained & algebraic | [Subquadratic.lean](WordRAM/ThreeSum/Decision/Subquadratic.lean), [Tiling.lean](MatrixMultiplication/Schonhage/Tiling.lean), [F2PolySystemSAT.lean](SAT/F2PolySystemSAT.lean) | `ThreeSum.Decision.exists_subquadratic_runs`, Schönhage tiling, sub-$2^n$ GF(2) polynomial SAT |

## Authoring, Layering & Cost Conventions

- **Separate functional spec from machine realization:** Prove mathematical correctness on pure
  Lean structures (`Algorithms/Lean/`), then refine into `Memory.Prog` + `Realizes`
  (`Algorithms/WordRAM/`) or native `Turing.MultiTapeTM` certificates (`polytime` / `ppt`). Never
  import `TimeM` or invent an ad-hoc tick monad.
- **Reuse shared primitives:** Reuse `Algorithms/WordRAM/` blocks (`CSR`, `MergeSort`,
  `CountingSort`, `BinarySearch`, `DFS`) and `DataStructure/` containers (`DisjointSet`,
  `PriorityQueue`, `Dictionary`, `Memory/PackedRecord`).
- **Keep pure math free of heavy machine imports:** Modules under `Algorithms/Lean/` should not
  import `WordRAM` unless bridging to a realization (verify fan-out with
  [check_hub_impact.py](../../scripts/check_hub_impact.py)).

## Golden-Path Exemplars

- **`scoped grind` potential & layout proofs:**
  [NesterovAGD.lean](Optimization/FirstOrder/NesterovAGD.lean) (potential-drop recurrences),
  [RAM.lean](LinearProgramming/StronglyPolynomial/RAM.lean) (`scoped grind` machine-spec helpers),
  and [Layout.lean](WordRAM/MinimumSpanningForest/Partition/Layout.lean).
- **Multi-stage Word-RAM architecture:** [DFS.lean](WordRAM/DFS.lean) (`CSR`, `Visit`,
  `ForwardDFS`, `Transpose`, `Kosaraju`, `Programs`) and [CountingSort.lean](WordRAM/CountingSort.lean).
