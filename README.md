# cslib-frontier

[![CI powered by Namespace](https://namespace.so/oss/badge.svg)](https://namespace.so/github-actions/?utm_source=oss&utm_campaign=cslib)

We’re building a library of computer science results, from algorithms to cryptography. We write
proofs in Lean, a language that lets a computer check each step. Our work builds on
[CSLib](https://github.com/leanprover/cslib).

## Explore a proof

An employee table has four rows and a department table has three. How can joining them on
department ID give six? Follow the matches by hand, then see how Lean checks the counting rule.
[Read the SQL walkthrough](https://www.cslib.io/cslib-frontier/guide/SQL-Query-Semantics/)
or [browse the guide](https://www.cslib.io/cslib-frontier/guide/). From the
[project site](https://www.cslib.io/cslib-frontier/) you can also explore the
[complexity-class inclusion table](https://www.cslib.io/cslib-frontier/class-inclusions/), the
[codebase and results views](https://www.cslib.io/cslib-frontier/viz/),
[registered results](https://www.cslib.io/cslib-frontier/viz/results.html),
[textbook coverage](https://www.cslib.io/cslib-frontier/viz/textbooks.html),
[cryptographic standards](https://www.cslib.io/cslib-frontier/viz/standards.html), and
[API declaration search](https://www.cslib.io/cslib-frontier/search.html).

## Use the library

Choose a [published tag](https://github.com/cslib-community/cslib-frontier/releases) matching
your Lean toolchain. If you need a newer commit without a tag, [pin a full commit SHA](manual/workflows/getting-started.md#use-cslib-frontier-from-your-own-project)
and copy that revision’s `lean-toolchain`. For Lean 4.37.0, add this dependency to
`lakefile.toml`:

```toml
[[require]]
name = "cslib-frontier"
git = "https://github.com/cslib-community/cslib-frontier"
rev = "v4.37.0"
```

Run `lake update cslib-frontier` and commit your `lake-manifest.json` to reproduce the build.
Names and imports can change between releases. Start with a single module, such as the one
that counts matching keys in the SQL walkthrough.

```lean
import CslibFrontier.Computability.Streaming.Frequency

open Cslib.Streaming

example : joinSize [1, 1, 2, 2] [1, 1, 2] = 6 := by
  rw [joinSize_eq_sum_map_count]
  decide
```

Save this as `Join.lean`. Run `lake build CslibFrontier.Computability.Streaming.Frequency`
followed by `lake env lean Join.lean`. Each occurrence of key 1 matches two rows, and each
occurrence of key 2 matches one.

## Get involved

**Share an idea.** What result do you wish you could look up here? Describe it in your own
words. A textbook page, a paper, or a small example can help someone else write the Lean proof.
[Suggest an idea](https://github.com/cslib-community/cslib-frontier/issues/new?body=I%27d+like+to+see+...%0A%0AA+source+or+example+is+...).

**Contribute a proof or correction.** [Open a pull request through GitHub](CONTRIBUTING.md#proposing-and-contributing-work).
Describe what you proved and the assumptions you used. Respond with commits or comments.
Reviewers handle the checks and merge queue. You can participate without running an agent.

**Working with an AI coding agent?** Pick an open issue that interests you. Try asking your agent,
“What’s already proved here? Show me a small example we could add.” Compare its statement
with the source, check it in Lean, and say how the agent helped when you share it for review.
[Browse open issues](https://github.com/cslib-community/cslib-frontier/issues) ·
[Contributing with AI](CONTRIBUTING.md#ai-assistance-and-review).

For setup instructions and the library index, see the [manual](manual/README.md).

## Library map: crown jewels & canonical spines

Start from the [Canonical spines index](manual/canonical-spines.md) before defining a new public
notion, or jump straight into a top-level area guide (`CslibFrontier/<Area>/AGENTS.md`) and its
verified headline modules:

| Area | Area guide | Canonical spine & selected headline results |
|---|---|---|
| `Computability/` | [Computability](CslibFrontier/Computability/AGENTS.md) · [Circuit](CslibFrontier/Computability/Circuit/AGENTS.md) · [WordRAM](CslibFrontier/Computability/WordRAM/AGENTS.md) | `P`, `NP`, `PSPACE`, `BPP`, `BQP`; Cook–Levin ([Completeness.lean](CslibFrontier/Computability/Complexity/CookLevin/Completeness.lean)), `IP = PSPACE` ([Shamir.lean](CslibFrontier/Computability/Complexity/Classes/IP/Shamir.lean)), Hopcroft–Paul–Valiant ([HopcroftPaulValiant.lean](CslibFrontier/Computability/Complexity/Classes/Space/HopcroftPaulValiant.lean)), Immerman–Vardi ([ImmermanVardi.lean](CslibFrontier/Computability/Complexity/ImmermanVardi.lean)), Andreev's almost-cubic formula lower bound ([AndreevCubic.lean](CslibFrontier/Computability/Circuit/Boolean/Formula/AndreevCubic.lean)) |
| `Foundations/` | [Foundations](CslibFrontier/Foundations/AGENTS.md) | `BitString` Fourier ([Fourier.lean](CslibFrontier/Foundations/BooleanAnalysis/Fourier.lean)), error-correcting codes ([Linear.lean](CslibFrontier/Foundations/Data/Code/Linear.lean)), expanders ([Expander/Basic.lean](CslibFrontier/Foundations/Combinatorics/Expander/Basic.lean)), Szemerédi–Trotter ([Incidences.lean](CslibFrontier/Foundations/Combinatorics/Incidence/SzemerediTrotter/Incidences.lean)), Kelley–Meka 3-AP-free bound ([KelleyMekaRoth.lean](CslibFrontier/Foundations/Combinatorics/Additive/KelleyMekaRoth.lean)), Faber–Krahn ([FaberKrahn.lean](CslibFrontier/Foundations/Analysis/Sobolev/FaberKrahn.lean)) |
| `Crypto/` | [Crypto](CslibFrontier/Crypto/AGENTS.md) · [UC](CslibFrontier/Crypto/Protocols/UC/AGENTS.md) | `Game` & `TwoStage` reductions, Module-LWE → Module-LWR ([LWR/Reduction.lean](CslibFrontier/Crypto/Computational/LWR/Reduction.lean)), AE → IND-CCA ([AEImpliesCCA.lean](CslibFrontier/Crypto/Computational/Encryption/Authenticated/AEImpliesCCA.lean)), Universal Composability ([Emulation.lean](CslibFrontier/Crypto/Protocols/UC/Emulation.lean), [Computational.lean](CslibFrontier/Crypto/Protocols/UC/Computational.lean)), scrypt parallel-ROM memory-hardness ([ParallelRO.lean](CslibFrontier/Crypto/Protocols/Scrypt/ParallelRO.lean)) |
| `Algorithms/` | [Algorithms](CslibFrontier/Algorithms/AGENTS.md) · [WordRAM](CslibFrontier/Algorithms/WordRAM/AGENTS.md) | Certified Word-RAM DFS/SCC ([DFS.lean](CslibFrontier/Algorithms/WordRAM/DFS.lean)), Fibonacci-heap Dijkstra ([Fibonacci.lean](CslibFrontier/Algorithms/WordRAM/Dijkstra/Fibonacci.lean)), planted-clique & SBM recovery ([EigenvectorPolyTime.lean](CslibFrontier/Algorithms/PlantedClique/EigenvectorPolyTime.lean), [Final.lean](CslibFrontier/Algorithms/CommunityDetection/Final.lean)), Nesterov AGD ([NesterovAGD.lean](CslibFrontier/Algorithms/Optimization/FirstOrder/NesterovAGD.lean)) |
| `DataStructure/` | [DataStructure](CslibFrontier/DataStructure/AGENTS.md) | `StateTransitionSpec` & `Memory.Prog` refinements, Count-Min sketch ([Probability.lean](CslibFrontier/DataStructure/CountMin/Probability.lean)), Pătraşcu–Demaine cell-probe lower bound ([InformationTransfer.lean](CslibFrontier/DataStructure/PrefixSums/CellProbe/InformationTransfer.lean)), Geometric Greedy BST deque ([Greedy.lean](CslibFrontier/DataStructure/SplayTree/Deque/Greedy.lean)), resizable succinct dictionaries ([LargeBlockPoolOps.lean](CslibFrontier/DataStructure/Dictionary/WordRAM/ResizableSuccinctWhp/LargeBlockPoolOps.lean)) |
| `Databases/` | [Databases](CslibFrontier/Databases/AGENTS.md) | Finite relations, `join` & `semijoin` ([Basic.lean](CslibFrontier/Databases/Relational/Basic.lean)), Yannakakis' algorithm for acyclic joins ([Yannakakis.lean](CslibFrontier/Databases/Relational/Yannakakis.lean)) |
| `Logics/` | [Logics](CslibFrontier/Logics/AGENTS.md) | Resolution & CDCL simulation ([Resolution/Proof.lean](CslibFrontier/Logics/Propositional/Resolution/Proof.lean), [CDCLSimulation.lean](CslibFrontier/Logics/Propositional/Resolution/CDCLSimulation.lean)), Frege PHP ([Pigeonhole.lean](CslibFrontier/Logics/Propositional/Frege/Pigeonhole.lean)), Cutting Planes interpolation ([Interpolation.lean](CslibFrontier/Logics/Propositional/CuttingPlanes/Interpolation.lean)), PC/NS/SOS, Hanf & Gaifman locality ([BoundedDegree.lean](CslibFrontier/Logics/FirstOrder/Locality/BoundedDegree.lean)) |
| `Probability/` | [Probability](CslibFrontier/Probability/AGENTS.md) | `PMF` calculus & stochastic domination, Ising Glauber mixing ([Ising.lean](CslibFrontier/Probability/MarkovChain/Ising.lean)), Keith Ball cube-slicing ([BallCubeSlicing.lean](CslibFrontier/Probability/AntiConcentration/BallCubeSlicing.lean)), Radhakrishnan–Ta-Shma extractor bounds ([RTBounds.lean](CslibFrontier/Probability/Extractor/RTBounds.lean)) |
| `GameTheory/` | [GameTheory](CslibFrontier/GameTheory/AGENTS.md) | `CostGame`/`PayoffGame`, Nash & correlated equilibria ([Correlated.lean](CslibFrontier/GameTheory/Strategic/Correlated.lean)), Arrow–Debreu existence ([ProductionExistence.lean](CslibFrontier/GameTheory/Market/ProductionExistence.lean)), Myerson & VCG ([Myerson.lean](CslibFrontier/GameTheory/Mechanism/Myerson.lean), [VCG.lean](CslibFrontier/GameTheory/Mechanism/VCG.lean)), Bondareva–Shapley core & Shapley value ([Core.lean](CslibFrontier/GameTheory/Cooperative/Core.lean), [ShapleyValue.lean](CslibFrontier/GameTheory/Cooperative/ShapleyValue.lean)) |
| `Languages/` | [Languages](CslibFrontier/Languages/AGENTS.md) | `ProbComp` & `OracleComp` ([Basic.lean](CslibFrontier/Languages/Probabilistic/Basic.lean), [OracleComp.lean](CslibFrontier/Languages/Probabilistic/OracleComp.lean)), three-valued SQL semantics ([Query.lean](CslibFrontier/Languages/SQL/Query.lean), [JoinSize.lean](CslibFrontier/Languages/SQL/JoinSize.lean)), Pure Type System confluence ([Confluence.lean](CslibFrontier/Languages/LambdaCalculus/PureTypeSystem/Confluence.lean)), Bode–Fano electrical bounds ([BodeFano.lean](CslibFrontier/Languages/Electrical/BodeFano.lean)) |
| `MachineLearning/` | [MachineLearning](CslibFrontier/MachineLearning/AGENTS.md) | Fundamental Theorem of PAC learning ([FundamentalTheorem.lean](CslibFrontier/MachineLearning/PACLearning/FundamentalTheorem.lean)), Littlestone regret lower bound ([AgnosticLowerBound.lean](CslibFrontier/MachineLearning/OnlineLearning/MistakeBound/AgnosticLowerBound.lean)), AdaBoost margin decay ([Margin.lean](CslibFrontier/MachineLearning/Boosting/Margin.lean)), RKHS representer ([Representer.lean](CslibFrontier/MachineLearning/Kernel/Representer.lean)) |
| `Privacy/` | [Privacy](CslibFrontier/Privacy/AGENTS.md) | `DifferentiallyPrivate` & `HammingAdjacent` ([Basic.lean](CslibFrontier/Privacy/DifferentialPrivacy/Basic.lean)), Laplace & Exponential mechanisms ([Laplace.lean](CslibFrontier/Privacy/DifferentialPrivacy/Laplace.lean), [ExponentialMechanism.lean](CslibFrontier/Privacy/DifferentialPrivacy/ExponentialMechanism.lean)), Rényi DP & advanced composition ([Renyi.lean](CslibFrontier/Privacy/DifferentialPrivacy/Renyi.lean), [AdvancedComposition.lean](CslibFrontier/Privacy/DifferentialPrivacy/AdvancedComposition.lean)), fingerprinting lower bounds ([FingerprintingLowerBound.lean](CslibFrontier/Privacy/DifferentialPrivacy/FingerprintingLowerBound.lean)) |
| `Systems/` | — | Executable crash-recovery journal ([SingleByteJournal.lean](CslibFrontier/Systems/Storage/SingleByteJournal.lean)) |
| `Tactic/` | [Tactic](CslibFrontier/Tactic/AGENTS.md) | Compositional certificate tactics (`polytime`, `ppt`, `logspace`, `realize`, `circuit_bound`, `fo_reduction`) and domain normalizers (`wram_exec`, `pmf_swap`, `supp_cases`, `cast_linarith`, `enc_len`) |

## Reference modules

When writing or refactoring Lean proofs, these modules illustrate local `simp` / `scoped grind`
APIs, concise representations, and modular splits:

- **Shared invariants, `simp` & `scoped grind` APIs:** [LargeBlockPoolOps.lean](CslibFrontier/DataStructure/Dictionary/WordRAM/ResizableSuccinctWhp/LargeBlockPoolOps.lean), [BinaryStone.lean](CslibFrontier/Logics/Propositional/Resolution/Regular/BinaryStone.lean), [UC/Norm.lean](CslibFrontier/Crypto/Protocols/UC/Norm.lean), and [PlanarPlacement.lean](CslibFrontier/Foundations/Combinatorics/Sunflowers/PlanarPlacement.lean).
- **Central theorem & clean representation:** [EqualitySet.lean](CslibFrontier/Computability/Languages/EqualitySet.lean), [IntervalDecomposition.lean](CslibFrontier/Computability/Circuit/Arithmetic/Noncommutative/IntervalDecomposition.lean), and [Confluence.lean](CslibFrontier/Languages/LambdaCalculus/PureTypeSystem/Confluence.lean).
- **Modular proof decomposition:** [SzemerediTrotter.lean](CslibFrontier/Foundations/Combinatorics/Incidence/SzemerediTrotter.lean), [KelleyMekaRoth.lean](CslibFrontier/Foundations/Combinatorics/Additive/KelleyMekaRoth.lean), and [Encryption/Authenticated.lean](CslibFrontier/Crypto/Computational/Encryption/Authenticated.lean).
