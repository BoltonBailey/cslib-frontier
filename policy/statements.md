# Statements and definitions

Part of [AGENTS.md](../AGENTS.md). Governs statements, citations, encodings, running times, and
security theorems.

## New statements and definitions

For cited results, state exact source version/locator and map quantifiers, hypotheses, models,
encodings, and resources to Lean (flagging material differences or weaker scope). Verify quotes
verbatim—invented/misattributed quotes block approval. Label original math without implying a
cited endpoint. Search existing notions before adding public defs; reuse/extend or explain parallels.

**Non-vacuity & boundary witnesses** (via library theorems, inline `private example`, or existing
subsystem test—never a new 1-to-1 test file; [CslibFrontierTests](build-and-files.md#what-belongs-in-cslibfrontiertests)):

| Case | Required witness |
|---|---|
| Subtle model boundaries (self-loops, parallel edges, transpose, malformed queries) | Concrete witness exercising the boundary |
| New/changed admitted resource class (`IsPPT`, time/space/input; #11067) | Concrete non-trivial member reading input across parameters (`∀ A, Class A → …` does **not** discharge non-vacuity) |
| Soundness/knowledge/security game (#11154) | Valid + invalid instances so cheating is satisfiable |
| Quantitative lower bound / separation / error premise (#11732, #12127) | Non-trivial evaluation at concrete admitted parameters (`ε < 1`, non-vacuous `S * ε`) |
| Extra internal guard beyond promise domain (#12128) | Boundary outside guard + failing instance |
| Degeneracy-prone predicate (rank-`≤1` projector, singleton code; #12136) | Non-degenerate passing + failing instance |

Retire a standalone witness only when downstream library theorems establish that *specific*
property (positive constructions never subsume negative, boundary-guard, or falsification tests).

### Faithful headlines

A *headline* is any theorem advertised as a cited result or property ("security", "soundness",
"hardness", "proof of knowledge", "is PPT") by name, docstring, manual, PR title, or
[results inventory](../results/README.md):

1. **Match the source:** quantifiers, hypotheses, model, adversaries/inputs, encodings, resources,
   and conclusion (apart from docstring-named, review-accepted formal-setting deviations such as
   two-world advantage with factor 2). Original math states its actual scope.
2. **No stand-ins under headline names:** A *stand-in* assumes a proof step, a property of a
   proof-built object (reduction/simulator/extractor/hybrid/decoder), a caller-supplied object whose
   existence/efficiency is proved, idealized own algorithms, a fixed finite instance, a weakened
   model/adversary class (including post-adversary `∃`), or an unproved stronger/novel assumption
   (source-conditional theorems are not stand-ins). Useful non-vacuous stand-ins land only as named
   steps (`…_of_reduction_le`, `…_of_realization`) opening their docstring by declaring they fall
   short, citing "a step of"/"after", keeping the objective open, and never claiming the cited
   result in PR title or inventory. "Limitations" alone never suffices.
3. **No vacuous headlines:** Contradictory hypotheses or trivial conclusions (transcript-ignoring
   extractor, surjective-commitment cheating predicate) block approval even if documented.
4. **Supersede stand-ins:** Delete or demote superseded stand-ins across code, docs, manuals,
   `ROADMAP.md`, and inventory (#5293; existing stand-ins on `main` are defects, not precedents).

### Running-time claims

Running times must come from machine semantics ([choosing-models.md](../manual/workflows/choosing-models.md)):

- **Word-RAM** (`Computability/WordRAM/`, `RAMTIME`): default for algorithm runtimes.
- **Multi-tape TMs** (`ComputableInO`, `ComputableInPolyTime`): polytime, complexity classes, TM bounds.
- **`PFunctor.FreeM` oracle/comparison counts:** admissible only when the cited result is a query bound.

**`TimeM` is permanently forbidden (#7636, #6301; `scripts/check_timem.py`):** rejects `TimeM`,
`✓`, `time_simps`, `time_spec`, `Cslib.Algorithms.Lean.MergeSort.MergeSort`, and any replacement
hand-charged cost/writer monad.

### The cited result is the unit of quality

Every cited-result headline (original math and rule-2 steps excepted) is either **Registered**
(`register_result` under `CslibFrontierResults/Entries/`, verified `theorem`+`locator` for every
source item via `scripts/results_registry.py`; paywalled/pagination notes go in `scope`/`reviewNote`)
or a **Step** (satisfying every rule-2 condition).

Registration requires an independent non-author **6-point primary-source check** in a separate
context (same fleet/account permitted; [review.md](review.md#review-cycle)) opening all named
definitions and answering in prose: (1) adversary class & resource bound; (2) randomness sampling
(scheme's own samplers vs exact/ideal); (3) object proved secure = object proved correct; (4)
quantifiers/parameters vs source; (5) assumptions used (source's or implied by it); (6) accepted
deviations (non-adversarial results answer 1–3 for their machines/inputs/objects or N/A). Meaning-
changing edits re-check affected points as a delta. Headline hardness assumptions must fix an
efficient adversary class, never leave it free. Register or reword existing unregistered cited
headlines when next touched.

### Structures for domain objects and records

Define domain objects, instances, certificates, configurations, and multi-field records as
documented `structure`s with named fields—never tuple synonyms or bare products in problem sets,
avoiding `.1.2` projection chains (#1764, #4385; `scripts/frontier_lint.py projections`). Keep `×`
for generic combinators, Cartesian products, and uncurried pairs (`Instance × List Bool → Bool`).

### Encodings in statements

Enforced on new/changed declarations (#1656; `scripts/check_encoding_readability.py` ratchets rule 1):

1. **Name repeated compound encodings** (nested `encProd`/`encList`/`encOption`/`encSum`/`encSigma`/
   `encDelimited`/`encPi`/`encDPi` appearing ≥3× in public decl types of a module, incl. length
   bounds) as a parameterized `abbrev` in that module or lowest shared module, and use it everywhere.
2. **Document layout** (order, framing, tag bits) in the `abbrev` docstring.
3. **Keep reducible:** `abbrev` only—never `def` or `local notation` (replace `local notation` when touched).
4. **Name domain encodings** (formulas, graphs, circuits, instances) even for single uses.
5. **Use `enc_structure`** ([pattern](../manual/workflows/choosing-models.md#write-the-contract-before-the-proof)).
   Migrations preserve encoded words (right-nested `encProd` directly; left-grouped via nested
   sub-records or `encOfEquiv`), add a checked equality `encX r = <old> (…)` (inline `private
   example` or subsystem test), and state `"encoded words unchanged"` in PR. Layout changes need
   coordinator approval + checked bidirectional efficiency/security transport.
6. **Show meaning-bearing choices** (unary/binary, graph/matrix rep, length-affecting framing) in name or first line.
7. **No hidden defaults:** never let elaborators/typeclasses choose encodings (`enc%` #1830 parked).
8. **General encoding for restricted classes:** `{x | x ∈ Problem ∧ Restricted x}` or hypothesis
   `Restricted x` on general `x : Instance` unless the source takes a witness/decomposition input
   (else name as a rule-2 step such as `TreeDecomp…`).

### Security theorems

Assume only: (a) named `Prop`-valued hardness assumptions relative to setup/component; (b) admitted
adversary class (`IsPPT`, `IsOraclePPT`, circuit bound); (c) source-given caller-component
properties. Never assume properties of proof-built objects, caller-supplied objects whose
existence/efficiency is proved, idealized own algorithms unless assumed by source, or post-
adversary `∃`-chosen parameters.

Register every named assumption in [assumptions.md](../manual/programs-crypto-and-probability/assumptions.md):
**Standard** (cited source with verified locator and named non-strengthening differences),
**Novel** (unlisted/strengthened; docstring states novelty, relation to standard assumptions,
plausibility + failing-instance test; supports only original results naming it, never cited
headlines), or **Vocabulary** (generic parameterized notion like `Game.Indistinguishable`, never a
primitive's own security notion; review checks supplied instance). Keep `"locator not verified"`
until source-checked in a PR and confirmed by a reviewer.

Write explicit reductions with efficiency witnesses (`isPPT_…`, `isOraclePPT_…`, circuit bound)
from the adversary certificate; lead with asymptotics (#4088;
[pattern](../manual/programs-crypto-and-probability/security-games-and-primitives.md#security-theorems-and-efficiency-witnesses)).
`Adv(A) ≤ f(Adv(B_A))` and `…_of_reduction_le` are lemmas, not security theorems. State model,
notion, and deviations; remove/demote replaced misformalizations (#5293).

**Automated checks (supplement review):** `scripts/check_hardness_assumptions.py`
(`--check-locator-ratchet`), `scripts/check_reduction_witnesses.py` (`--check-gap-ratchet`; new
computational reductions ship with witness or verified `via_certified_program`, not a new `gap`),
and `scripts/check_security_premises.py` (advisory scan + daily `main` report). Never open PRs
solely to reclassify baseline entries.
