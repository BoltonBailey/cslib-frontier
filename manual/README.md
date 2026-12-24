# cslib-frontier Operator's Manual

This is the substantial manual for humans or agents using, changing and reviewing the
cslib-frontier codebase. It explains models, tactics, proof interfaces, design and development
procedures. It assumes basic Lean literacy; a human should be able to follow the workflows
with a text editor, Git, Python and Lake. AI tools are optional.

The separate [Agent Operator's Manual](AGENT_OPERATORS.md) is a short guide for the human
driving agents: choosing roles, assigning work, requesting review, handing off and intervening.
Use that manual to direct a session, and this manual for the codebase operations performed
within it.

Start with [getting a checkout and checking a complete client](workflows/getting-started.md).
The [first contribution exercise](workflows/getting-started.md#a-first-worked-example)
leads from an isolated branch through a successful check, an expected failure, its repair,
and a reviewable handoff. [Choose a model](workflows/choosing-models.md) before stating a
resource bound: the encoding and cost convention are part of the theorem.

| Task | Route |
|---|---|
| Onboard a checkout and verify a warm build in `<60s` | [60-second quickstart](quickstart.md) |
| Build, inspect and change a first client | [Get started](workflows/getting-started.md) |
| Use the library in another Lean project | [Add a pinned dependency](workflows/getting-started.md#use-cslib-frontier-from-your-own-project) |
| State a model and resource contract | [Choose a model](workflows/choosing-models.md) |
| Look up the canonical definition, starter test, or `simp`/`grind` set for a domain | [Canonical spines](canonical-spines.md) |
| Browse verified headline results and golden-path refactoring exemplars | [Crown jewels and golden-path exemplars](canonical-spines.md#crown-jewels-and-golden-path-exemplars) |
| Compose deterministic certificates or prove P/NP membership | [Deterministic workflows](workflows/deterministic-workflows.md) |
| Write randomized or oracle programs and prove efficiency | [Probabilistic workflows](workflows/probabilistic-workflows.md) |
| Audit a UC security claim, its TCB and model deviations | [Audit a UC security claim](workflows/uc-tcb-audit.md) |
| Locate a theorem and check its assumptions | [Find results](workflows/finding-results.md) |
| Understand a failed proof or build | [Troubleshoot](workflows/troubleshooting.md) |
| Prepare, validate and review a change | [Contribute and review](workflows/contributing.md) |
| Run the one-page pre-push and cold-review quality gate | [Preflight checklist](preflight-checklist.md) |
| Look up a command or term | [Commands and vocabulary](COMMANDS.md) |
| Coordinate implementation and review | [Participant and reviewer procedures](workflows/agent-operations.md) |
| Direct agents as their human operator | [Agent Operator's Manual](AGENT_OPERATORS.md) |

## Library map

For a starting-point index of canonical definitions, starter tests, and registered `simp` /
`scoped grind` sets, see [Canonical spines](canonical-spines.md) (the Lean source and docstrings
remain authoritative when they move ahead). The [reference chapters](index.md) and
[model map](model-map.md) are frozen snapshots from November 2026. For current declarations, search
the [API reference](https://www.cslib.io/cslib-frontier/search.html) or open the
[Lean source](../CslibFrontier/). The [results inventory](../results/README.md) lists selected theorems and their sources. The [guide](https://www.cslib.io/cslib-frontier/guide/) walks
through checked examples, and the [codebase views](https://www.cslib.io/cslib-frontier/viz/) show
how the modules depend on each other and how the library has grown.

Start with an area guide, which lists the area's main modules, results and conventions, or with a
chapter of the published guide. The archived chapters give background but no longer follow the source.

| Source directory | Start here | Archived background |
| --- | --- | --- |
| `Computability/` | [Area guide](../CslibFrontier/Computability/AGENTS.md), with [circuit](../CslibFrontier/Computability/Circuit/AGENTS.md) and [Word-RAM](../CslibFrontier/Computability/WordRAM/AGENTS.md) guides. Chapters: [NP-Completeness](https://www.cslib.io/cslib-frontier/guide/NP-Completeness/), [Complexity Beyond NP](https://www.cslib.io/cslib-frontier/guide/Complexity-Beyond-NP/). Examples: [polynomial time](../CslibFrontierTests/PolyTimeTactic.lean), [time classes](../CslibFrontierTests/TimeClasses.lean), [NP-completeness](../CslibFrontierTests/NPCompleteness.lean), [uniform circuits](../CslibFrontierTests/UniformCircuits.lean). | [Machines and complexity classes](machines-and-classes/index.md), [circuits](circuits-logic-and-other-models/index.md) |
| `Algorithms/` | [Area guide](../CslibFrontier/Algorithms/AGENTS.md), with a [Word-RAM](../CslibFrontier/Algorithms/WordRAM/AGENTS.md) guide. Chapters: [Verified Algorithms](https://www.cslib.io/cslib-frontier/guide/Verified-Algorithms/), [Unweighted Graph Matching](https://www.cslib.io/cslib-frontier/guide/Unweighted-Graph-Matching/). Example: [Dijkstra](../CslibFrontierTests/Dijkstra.lean). | [Algorithms, memory and data structures](algorithms-and-memory/index.md) |
| `DataStructure/` | [Area guide](../CslibFrontier/DataStructure/AGENTS.md). Chapter: [Streaming and Sketching](https://www.cslib.io/cslib-frontier/guide/Streaming-and-Sketching/). Example: the [Count-Min sketch](../CslibFrontierTests/CountMin.lean) and its [accuracy bound](../CslibFrontier/DataStructure/CountMin/Probability.lean). | [Dictionaries and hashing](algorithms-and-memory/dictionaries-hashing-and-randomized.md) |
| `Crypto/` | [Area guide](../CslibFrontier/Crypto/AGENTS.md), with a [universal composability](../CslibFrontier/Crypto/Protocols/UC/AGENTS.md) guide. Chapters: [Probabilistic Programs and Cryptography](https://www.cslib.io/cslib-frontier/guide/Probabilistic-Programs-and-Cryptography/), [Universal Composability](https://www.cslib.io/cslib-frontier/guide/Universal-Composability/). Examples: [probabilistic polynomial-time programs](../CslibFrontierTests/PPTTactic.lean), [oracle reductions](../CslibFrontierTests/OraclePPT.lean). | [Cryptography](programs-crypto-and-probability/index.md) |
| `Databases/` | [Area guide](../CslibFrontier/Databases/AGENTS.md). Chapter: [Finite Relational Queries](https://www.cslib.io/cslib-frontier/guide/Finite-Relational-Queries/). Examples: [natural join and semijoin](../CslibFrontierTests/Databases/Relational.lean) on finite relations, [Yannakakis' algorithm](../CslibFrontierTests/Databases/Yannakakis.lean) on join trees. | — |
| `Languages/`, `Probability/` | [Languages guide](../CslibFrontier/Languages/AGENTS.md), [Probability guide](../CslibFrontier/Probability/AGENTS.md). Chapter: [SQL Query Semantics](https://www.cslib.io/cslib-frontier/guide/SQL-Query-Semantics/). Example: [SQL join sizes](../CslibFrontierTests/Languages/SQL/JoinSize.lean). | [Probabilistic programs and their semantics](programs-crypto-and-probability/programs-and-realization.md), [SQL semantics](circuits-logic-and-other-models/sql-semantics.md) |
| `Privacy/` | [Area guide](../CslibFrontier/Privacy/AGENTS.md). Chapter: [Differential Privacy](https://www.cslib.io/cslib-frontier/guide/Differential-Privacy/). Examples: [mechanisms and their limits](../CslibFrontierTests/Privacy/DifferentialPrivacy.lean). | [Differential privacy](programs-crypto-and-probability/protocols-and-privacy.md) |
| `Logics/` | [Area guide](../CslibFrontier/Logics/AGENTS.md). Chapters: [First-Order Logic with Operators](https://www.cslib.io/cslib-frontier/guide/First-Order-Logic-with-Operators/), [Proof Complexity](https://www.cslib.io/cslib-frontier/guide/Proof-Complexity/). Examples: [fixed points and transitive closure](../CslibFrontierTests/FOOperators.lean), [Immerman–Vardi](../CslibFrontier/Computability/Complexity/ImmermanVardi.lean). | [Proof complexity](circuits-logic-and-other-models/proof-systems.md), [finite-model logic](circuits-logic-and-other-models/finite-model-logic.md) |
| `MachineLearning/` | [Area guide](../CslibFrontier/MachineLearning/AGENTS.md). Chapter: [Game Theory and Learning](https://www.cslib.io/cslib-frontier/guide/Game-Theory-and-Learning/). | [Learning and property testing](circuits-logic-and-other-models/learning-and-testing.md) |
| `GameTheory/` | [Area guide](../CslibFrontier/GameTheory/AGENTS.md). Chapter: [Game Theory and Learning](https://www.cslib.io/cslib-frontier/guide/Game-Theory-and-Learning/). | [Strategic games](algorithms-and-memory/strategic-games.md), [mechanism design](algorithms-and-memory/mechanism-design.md) |
| `Systems/` | Storage and crash recovery: a [single-byte transaction journal](../CslibFrontier/Systems/Storage/SingleByteJournal.lean), with [checked examples](../CslibFrontierTests/SingleByteJournal.lean). | — |
| `Tactic/` | [Area guide](../CslibFrontier/Tactic/AGENTS.md), [tactic cookbook](tactic-cookbook.md). | [Proof automation](design-and-assurance/automation.md) |
| `Foundations/` | [Area guide](../CslibFrontier/Foundations/AGENTS.md) to the [general mathematics](../CslibFrontier/Foundations/) used by the other areas. Chapters: [Analysis of Boolean Functions](https://www.cslib.io/cslib-frontier/guide/Analysis-of-Boolean-Functions/), [Error-Correcting Codes](https://www.cslib.io/cslib-frontier/guide/Error-Correcting-Codes/). | — |

The deterministic polynomial-time examples build on Christian Reitwiessner's tidy machine
calculus. The [Clique proof](../CslibFrontier/Computability/Complexity/Problems/Clique.lean)
uses graph complementation to reduce Independent Set to Clique. The
[reduction index](../CslibFrontier/Computability/Complexity/Reduction.lean) points to more
NP-completeness proofs.

## Maintain the procedure pages and registries

Under the [contribution policy](../CONTRIBUTING.md#maintaining-the-manuals), a change to a
procedure or role updates the page that describes it, and a change to a fact recorded in a
registry updates the registry. Nothing else in a PR requires a manual edit. Read the
[maintenance procedure](MAINTAINING.md) for what to inspect and how to validate it.

```bash
python3 scripts/check_operator_manual.py
python3 scripts/test_operator_manual.py
```

Run these commands from the repository root. The first checks local links, visual markup, the
book's chapter lists and the identity of contextual Lean excerpts against the current source
(in frozen chapters, only their own markup and the links between them);
the second exercises failure cases of that checker. Neither compiles Lean or establishes that
the prose describes the right mathematics. Check affected complete clients through Lake as the
workflows describe.

## Read or build the manuals

Markdown is canonical and readable directly in the checkout. To generate the editable
LaTeX source and PDF for each manual:

```bash
python3 scripts/build_operator_manual.py
python3 scripts/build_operator_manual.py --agent-manual
```

The [build instructions](BUILD.md) list optional publishing tools and output locations.
Book products live under ignored `manual/_build/`; optional research exports use
`manual/_generated/`. Neither is maintained by hand.

## History

The [History](history/index.md) part keeps the dated record from the complexitylib period: the
2 November 2026 source survey from which the reference chapters grew, and the study of the
library's automated development. Its measurements stay fixed to their stated revision; they
explain earlier decisions but do not describe the current library.
