# Results and reference inventory

The canonical collection lives under `CslibFrontierResults/` (existing entries in [Entries.lean](../CslibFrontierResults/Entries.lean) and topic modules under `CslibFrontierResults/Entries/`, discovered automatically by Lake via a `.submodules` glob): readable Lean
commands with real theorem identifiers. This is the initial collection for
[#2012](https://github.com/cslib-community/cslib-frontier/issues/2012), not a complete inventory
or a claim that every cited paper is fully formalized.
Initial collection: Christian Reitwiessner, with Codex assistance.

The collection includes all headline groups that the curated formal abstracts selected until
they were retired on 2026-11-08, registered against the library theorems that the abstracts'
bridges applied—including the library-original depth-two weighted threshold circuit bounds for
Andreev's function, registered with `original := true` and `sources := []` in
[AndreevThreshold.lean](../CslibFrontierResults/Entries/AndreevThreshold.lean). For the initial
cited abstract entries, bibliography keys come from the library modules' citations; source
theorem numbers and locators not yet verified at the primary source are left `unverified`. The
bibliography remains [references.bib](../references.bib); it is not copied into another authored
manifest.

The [OpenAI and Anthropic source map](complexity-source-map.md) connects matrix multiplication,
tensor restriction, VP versus VNP and logspace results to their Lean statements and open proofs.

The [Handbook of Formal Languages audit](rozenberg-salomaa-1997.md) maps 29 selected results
across all three volumes to Frontier and its pinned dependencies. Chapters audited item by item,
currently Chapter I.2 (Yu, *Regular Languages*), are in
[rozenberg-salomaa-1997-audited-chapters.md](rozenberg-salomaa-1997-audited-chapters.md), which
the Books page scores (with a companion section map for Chapter II.9 in
[handbook-2-9-automata-for-matching-patterns.md](handbook-2-9-automata-for-matching-patterns.md)).
The [Handbook project issue](https://github.com/cslib-community/cslib-frontier/issues/9974)
indexes the full 33-chapter plan and further formalization targets.

The [Open Data Structures audit](morin-2019.md) maps Pat Morin’s 75 numbered results alongside the
algorithms, definitions and unnumbered claims to Frontier and its pinned dependencies.
Its [exercise companion](morin-2019-exercises.md) indexes all 170 exercises across the
source editions and explains the numbering differences.

The [Arora–Barak 2007 draft audit](arora-barak-2007.md) records a source-pinned chapter-level
coverage comparison, including missing endpoints, partial matches and source/model problems.
Its chapters 6–7 records distinguish native circuit/randomized endpoints from uniformity,
expected-time and expander-concentration gaps and identify literal source defects.
Its Chapter 11 connectivity milestone records the exact total edge-query lower bound and its
empty-graph conventions; it does not establish the other chapter endpoints.
The native BP·NP = AM milestone identifies the bounded-error NP operator with AM for
arbitrary instance encodings and derives NP advice.
[`setOf_bpReducible_ThreeSAT` and `AMk_two_eq_setOf_bpReducible_ThreeSAT`](../CslibFrontier/Computability/Complexity/Classes/ArthurMerlin/RandomizedReduction.lean)
identify the languages admitting randomized reductions to 3SAT with both BP·NP and AM[2].
For bit-string languages this correspondence, [`BPOp_NP_subset_NPPoly`](../CslibFrontier/Computability/Complexity/Classes/ArthurMerlin/Operators.lean)
and [`Rudich.exists_nondetCircuit_of_mem_NPPoly`](../CslibFrontier/Computability/Circuit/Boolean/NaturalProof/Rudich.lean)
give the forward inclusion in [Chapter 7, Exercise 5](arora-barak-2007-exercises.md) by composition.
Every such language has polynomial-size nondeterministic circuits.
The full circuit characterization of NP/poly remains open. Registry admission for BP·NP = AM
awaits an independent source check.
Its chapters 8–10 record distinguishes constant-round protocols, counting-oracle interfaces
and quantitative crypto bounds. The native `dip-eq-np` entry covers deterministic interaction in the oracle-PPT IP model;
`perfect-soundness-ip-subset-np` covers perfect soundness with any positive completeness.
Its Chapter 16 leftover-hash milestone derives the draft's entropy `k/δ` and error
`√(2δ)` for all positive `δ` and all lengths, with digest-first concatenation;
it asserts no efficiency or short-seed bound and leaves the broader extractor objective open.
Its Chapter 14 record includes a checked degree obstruction to the draft's literal
circuit-to-determinant statement.
Its chapters 11–13, 15, 21 and 22 distinguish exact endpoints, model restrictions and
source defects. The later expected-cost Yao endpoint includes numerical equality, optimal
finite-support algorithms and hard distributions for arbitrary output types; the three-bit
majority example has exact expected complexity $8/3$, including the arbitrary-tree lower bound. The later Chapter 11
Exercise 1 endpoint bounds relevant coordinates by $s4^s$ and gives an explicit logarithmic
maximum-sensitivity lower bound. Chapter 22 preserves the constant-free formula restriction and the open
corrected density-amplification objective.
Chapters 16–17 distinguish finite pseudorandomness/coding
results from uniform machine bounds and general-hardness endpoints; this is not a claim of
book-wide coverage. Its companion [exercise inventory](arora-barak-2007-exercises.md) classifies
every end-of-chapter exercise as establishing new theory, covered, a source issue or routine.

The [Goldreich draft audit](goldreich-2007.md) records a source-pinned chapter-level coverage comparison
for *Computational Complexity: A Conceptual Perspective*, including the any-output bounded-termination
endpoints of Exercises 4.6–4.7 in the documented total-decoder representation. It is not a claim of
book-wide coverage. Exercise 8.43 has the varying-density product and constant-set
real half-length power, with normalized spectral-parameter transport. Exercise 8.44
(`goldreich-expander-visit-count` in [VisitCount](../CslibFrontier/Foundations/Combinatorics/Expander/VisitCount.lean))
has selected-time hitting, factorial-moment and integer-tail bounds, including strict half-visits
for odd and even positive lengths, without sampler or runtime claims; its
[audit section](goldreich-2007.md#exercise-844-visit-counts) and the
[exercise inventory](goldreich-2007-exercises.md) record the strictness (`1 ≤ m ≤ L`,
`ρ + η² > 0`) and integer `m = αL` conventions that qualify the printed statement.
Exercise 9.21 now has plurality correction and the unconditional rejection bound for all finite
abelian groups, including trivial groups, without computational representation claims.
Its companion [exercise inventory](goldreich-2007-exercises.md) classifies the end-of-chapter
exercises of chapters 2 and 5–10 as establishing new theory, covered, a source issue or routine.

The [Katz–Lindell citation index](katz-lindell-2020.md), contributed by Jonathan Katz, lists
items from *Introduction to Modern Cryptography* (3rd ed., `KatzLindell2020`) cited in Lean
and records their formalization status. The list is searchable on the
[Books page](https://www.cslib.io/cslib-frontier/viz/textbooks.html#book=katz-lindell).

Three curated cryptographic standards catalogs index formalized IETF/IRTF-CFRG, NIST, and C2SP
specifications on `main` (each pairing pinned spec references, exact Lean modules and headline
declarations, test vectors/witnesses, security games, reductions, hardness assumptions, and a
Spec-Author Review Guide), rendered interactively on the
[Standards page](https://www.cslib.io/cslib-frontier/viz/standards.html):

- [IETF & IRTF-CFRG standards catalog](standards-ietf-cfrg.md) (RFC 9497 OPRF/VOPRF/POPRF,
  RFC 9591 FROST, CFRG CPace & PQ-PAKE, RFC 9381 DLEQ-VRF, CFRG BBS/BBS+ & BLS, RFC 9180 DH-KEM
  foundations, RFC 2104/4231 HMAC, RFC 8017 `I2OSP`/`MGF1`, and `VOLE-ACT` anonymous tokens)
- [NIST standards & PQC portfolio catalog](standards-nist.md) (FIPS 203 ML-KEM, FIPS 204 ML-DSA,
  FIPS 205 SLH-DSA, Draft FIPS 206 / Falcon v1.2, FIPS 202 SHA-3/SHAKE, FIPS 180-4 SHA-2,
  FIPS 198-1 HMAC, FIPS 197 AES S-box/Canright, SP 800-38D GHASH, SP 800-38B CMAC, SP 800-38A
  modes, SP 800-90A CTR_DRBG, HQC, FAEST, UOV, Classic McEliece, and additional PQC signatures)
- [C2SP specifications & shared foundations catalog](standards-c2sp.md) (verified `main`
  foundations and open spec layers for `tlog-tiles`/`tlog-checkpoint`, `X-Wing`, `age`, and `CCTV`)

## Source-pinned coverage audits and notes

In addition to the notes above, `results/` holds source-pinned textbook and monograph coverage
audits across areas, a citation index, and a paper proof note. The seventeen textbook/monograph
audits listed in [tools/viz/audits.py](../tools/viz/audits.py) (`BOOKS`) are browsable with
per-chapter scorecards on the
[Books page](https://www.cslib.io/cslib-frontier/viz/textbooks.html);
[katz-lindell-2020.md](katz-lindell-2020.md) is listed there under `CITATION_INDEXES` as a
searchable citation index rather than a coverage scorecard, while
[morin-2019.md](morin-2019.md) (coverage audit of all 75 numbered results,
[#14794](https://github.com/cslib-community/cslib-frontier/pull/14794)) and
[derandomization-without-stretch-growth.md](derandomization-without-stretch-growth.md) (paper
proof note for [#5452](https://github.com/cslib-community/cslib-frontier/issues/5452), not a
coverage audit) are not listed in `tools/viz/audits.py`:

| Source | Area | File |
|---|---|---|
| Arora–Barak (2007 draft), *Computational Complexity* | Complexity | [arora-barak-2007.md](arora-barak-2007.md) ([exercises](arora-barak-2007-exercises.md)) |
| Goldreich (2007 draft), *Computational Complexity* | Complexity | [goldreich-2007.md](goldreich-2007.md) ([exercises](goldreich-2007-exercises.md)) |
| Jukna (2012 draft), *Boolean Function Complexity* | Circuit complexity | [jukna-2012.md](jukna-2012.md) |
| Vadhan (2012), *Pseudorandomness* | Pseudorandomness | [vadhan-2012.md](vadhan-2012.md) |
| O'Donnell (2014), *Analysis of Boolean Functions* | Boolean analysis | [odonnell-2014.md](odonnell-2014.md) |
| Guruswami–Rudra–Sudan (2025 draft), *Essential Coding Theory* | Coding theory | [guruswami-rudra-sudan-2025.md](guruswami-rudra-sudan-2025.md) |
| Boneh–Shoup (v0.6, 2023), *A Graduate Course in Applied Cryptography* | Cryptography | [boneh-shoup-2023.md](boneh-shoup-2023.md) |
| Chiesa–Yogev (2024), *Building Cryptographic Proofs from Hash Functions* | Cryptography | [chiesa-yogev-2024.md](chiesa-yogev-2024.md) |
| Katz–Lindell (3rd ed., 2020), *Introduction to Modern Cryptography* (citation index; no coverage denominators) | Cryptography | [katz-lindell-2020.md](katz-lindell-2020.md) |
| Dwork–Roth (2014), *The Algorithmic Foundations of Differential Privacy* | Differential privacy | [dwork-roth-2014.md](dwork-roth-2014.md) |
| Libkin (2004), *Elements of Finite Model Theory* | Finite model theory | [libkin-2004.md](libkin-2004.md) |
| Immerman (1999), *Descriptive Complexity* (verified chapters) | Descriptive complexity | [immerman-1999.md](immerman-1999.md) |
| Rozenberg–Salomaa, eds. (1997), *Handbook of Formal Languages* (audited chapters) | Formal languages | [rozenberg-salomaa-1997-audited-chapters.md](rozenberg-salomaa-1997-audited-chapters.md) |
| Nisan–Roughgarden–Tardos–Vazirani (2007), *Algorithmic Game Theory* | Algorithmic game theory | [nrtv-2007.md](nrtv-2007.md) |
| Williamson–Shmoys (2011), *The Design of Approximation Algorithms* | Approximation algorithms | [williamson-shmoys-2011.md](williamson-shmoys-2011.md) |
| Morin (2019 source revision), *Open Data Structures* (coverage audit; not in `tools/viz/audits.py`) | Data structures | [morin-2019.md](morin-2019.md) |
| Levin–Peres (2nd ed., 2017), *Markov Chains and Mixing Times* | Probability / Markov chains | [levin-peres-2017.md](levin-peres-2017.md) |
| Shalev-Shwartz–Ben-David (2014), *Understanding Machine Learning* | Statistical learning | [shalev-shwartz-ben-david-2014.md](shalev-shwartz-ben-david-2014.md) |
| Mohri–Rostamizadeh–Talwalkar (2nd ed., 2018), *Foundations of Machine Learning* | Statistical learning | [mohri-2018.md](mohri-2018.md) |
| Derandomization without a stretch growth assumption (paper proof note for [#5452](https://github.com/cslib-community/cslib-frontier/issues/5452); not a coverage audit and not in `tools/viz/audits.py`) | Pseudorandomness | [derandomization-without-stretch-growth.md](derandomization-without-stretch-growth.md) |

## Authoring

For example, an entry records the source paper's theorem name or number separately from its
section/page locator:

```lean
register_result "first-order-logspace" where
  title := "Fixed first-order queries are decidable in logarithmic space"
  topic := "descriptive complexity"
  sources := [
    { paper := Immerman1999, theorem := "Theorem 3.1", locator := unverified }
  ]
  theorems := [
    Cslib.Logic.Vocabulary.queryLanguage_mem_L,
    Cslib.Logic.FO.Definable.queryLanguage_mem_L
  ]
  scope := "Fixed relational first-order sentences; inspect the full entry's model restrictions."
```

This is an excerpt illustrating the syntax; the full entry preserves the precise scope.
Source identifiers come from recorded repository documentation, not a new primary-source audit.
Use `unverified` explicitly when a source theorem name/number or locator has not been collected.
Do not guess an identifier or use a section number as if it were a theorem number.

Four optional clauses extend `register_result` while keeping existing entries unchanged:

- **`original := true`** (default `false`): marks a library-original result that does not claim a
  cited external endpoint ([policy/statements.md](../policy/statements.md)). `sources` may then be
  `[]` or omitted; cited entries (`original := false`) still require at least one source.
- **`corollaries := [Decl₁, Decl₂]`**: optional public theorems related to or accompanying the
  headline (such as cross-module optimality or scheme-correctness theorems), validated as public
  theorems without relaxing the single-module ownership invariant on primary `theorems`.
- **`review := .recorded | .agentReviewed | .externalAgentReviewed | .humanReviewed`** (default
  `.recorded`) and **`reviewNote := "..."`**: explicit source-review provenance. Every tier above
  `.recorded` requires a non-empty `reviewNote` naming who checked the statement, the source
  version (here or in `sources`), and a link to the evidence.
  Use the weakest tier supported across all headline theorems and explain any differences in coverage in the
  note. Changing `scope` never confers review credit. The exported `review_status` mirrors
  `source_review` exactly. Agent reviews are never recorded as `.humanReviewed`. Every tier above
  `.recorded` also requires verified `theorem` and `locator` fields for every entry in `sources`
  (keep paywalled or unverified historical credit in `scope` or `reviewNote`, not `sources`, and
  move `pagination unverified` caveats out of `locator`).

Elaboration also records the declaring registry file and 1-based line (`registry_file`,
`registry_line`) so rendered catalogues and audit packets link straight to the entry.

Ordinary Lean name resolution provides editor navigation and fails compilation for missing
imports or renamed declarations. The command also rejects private names, non-propositions,
repeated IDs/references and theorem lists spanning different defining modules. It derives fully
qualified names and module ownership; these are not maintained as duplicate strings.

`CslibFrontierResults` is a separate local documentation library built from a Lake `.submodules`
glob (`lake build CslibFrontierResults`). Mathematical modules do not import the registry. Compiled
environment entries survive imports and are exported by
[ExportResults.lean](../scripts/ExportResults.lean), which discovers every `.lean` module under
`CslibFrontierResults/` directly. Place new `register_result` entries in topic modules under
`CslibFrontierResults/Entries/` (importing `CslibFrontierResults.Registry` and the defining library
module) so concurrent pull requests touch only their own topic module and never collide on
[Entries.lean](../CslibFrontierResults/Entries.lean) or a shared root aggregator.
JSON is generated output; there is no hand-maintained `registry.json`.

## Reading and checking

Run from the repository root:

```bash
lake build CslibFrontierResults
python3 scripts/results_registry.py                  # collection and bibliography checks
python3 scripts/results_registry.py --from-source    # source-only metadata and locator checks
python3 scripts/results_registry.py --markdown       # results grouped by canonical topic
python3 scripts/results_registry.py --papers         # grouped by cited bibliography key
python3 scripts/results_registry.py --topics         # area taxonomy, topic merges and review counts
python3 scripts/results_registry.py --warn-unmapped-topics  # warn on unmapped freeform topics
python3 scripts/results_registry.py --json           # generated combined inventory
python3 scripts/results_registry.py --compiled       # original public-theorem metadata
```

Generated JSON preserves all legacy entry keys (`id`, `title`, `topic`, `module`, `theorems`,
`sources`, `source_review`, `scope`) and adds `canonical_topic`, `area`, `original`,
`review_status`, `review_note`, `corollaries` (with `corollary_modules` when non-empty),
`registry_file`, `registry_line`, and `locators_verified`.

## Human source-audit packets

[audit_packet.py](../scripts/audit_packet.py) assembles self-contained Markdown (or `--json`)
source-audit packets so a human mathematician or outside-fleet reviewer can verify a headline
against its primary source without chasing definitions across modules:

```bash
python3 scripts/audit_packet.py --queue --top 15             # highest-impact unverified headlines
python3 scripts/audit_packet.py --id subexponential-sat      # packet by registry slug
python3 scripts/audit_packet.py --theorem GapIndependentSet_npHard --depth 2
python3 scripts/audit_packet.py --module CslibFrontier.Computability.PCP.Approximation.IndependentSet
python3 scripts/audit_packet.py --id accepted-certificate-measure --compiled  # include .olean types
python3 scripts/audit_packet.py --meaning-hash --id subexponential-sat        # deterministic meaning hash
python3 scripts/audit_packet.py --check-stale                                 # audited entries vs recorded audit commits
python3 scripts/audit_packet.py --check-stale --since HEAD~20                 # compare headlines against a git ref
python3 scripts/audit_packet.py --write-hashes /tmp/hashes.json               # export external snapshot (not committed)
```

Each packet combines (1) explicit human-versus-agent review status, deterministic meaning hash,
module/registry `#L` links,
and downstream library reach; (2) verbatim `references.bib` entries with DOI/arXiv/ePrint links,
edition-pinning notes, matching [sources.md](../manual/sources.md) entries and textbook-audit rows;
(3) theorem docstrings, signatures, active `variable` binders and a hypothesis table for
[AGENTS.md](../AGENTS.md#review-cycle) `(i)`–`(iv)` classification; (4) opened `CslibFrontier/`
definitions, structures and `enc_structure` declarations up to `--depth` (default `2`); (5) matched
[assumptions.md](../manual/programs-crypto-and-probability/assumptions.md) rows, advisory baseline
hits, nearby `CslibFrontierTests/` witnesses and `scope`; and (6) a pasteable checklist covering
the six-point correspondence check of [policy/statements.md](../policy/statements.md). It falls
back to reading `CslibFrontierResults/` from source when `--from-source` is passed or build outputs
are absent.

`--meaning-hash` and `--check-stale` compute deterministic SHA-256 meaning hashes over each
headline's normalized theorem signature(s), active `variable` binders, and definitions resolved
across the full transitive `CslibFrontier` import closure (plus pinned `Cslib.*` from
`.lake/packages/cslib` when present). Normalization strips line comments, nested block comments,
docstrings, trailing horizontal whitespace, blank lines, and theorem proof bodies **while
preserving line breaks and significant leading indentation**, so layout-sensitive Lean constructs
(such as nested `do` blocks) change hash when indentation changes. Any non-primitive identifier
that cannot be resolved to a hashed definition (such as `Mathlib.*` declarations, absent `Cslib.*`
packages, or unresolved names) is listed in `untracked_deps`; entries whose tracked definitions
match but have non-empty `untracked_deps` are reported as `unchanged_partial`
(`unchanged (N untracked)`), never unqualified `fresh`. Implicit typeclass instances and notation
macros are not resolved in source-only mode.

There is no committed meaning-hash baseline file. By default, `--check-stale` (exiting `0` unless
`--fail-on-stale` is set) compares every audited entry (`review_status != "recorded"`) dynamically
against its recorded audit commit—the newest explicit commit SHA in `reviewNote` that is an
ancestor of `HEAD`, or otherwise the newest commit from `git blame` on the entry's
`review`/`reviewNote` lines in `registry_file`—and reports `recorded` entries as
`unaudited`. Introduce a digit-only abbreviated SHA with `commit`, as in
`re-audited at commit 9494601326`. Git must resolve the prefix uniquely to a commit.
Pass `--since REF` to compare all headlines
against any git commit, or `--hashes-file PATH` to compare against an external snapshot emitted by
`--write-hashes PATH`. `--queue` preserves its reach/risk priority order and shows staleness only
as an informational column when `--since` or `--hashes-file` is passed.

The generated Markdown contains declaration links into the API documentation, scope notes,
recorded source theorem names or numbers, additional locators and bibliography links. Links
follow `main`, so proposed entries appear there after integration.

The reader refuses stale registry outputs before exporting. CI additionally uses the existing
Lean output reader to check original declaration kind, public visibility and module ownership
for the combined inventory. This matters under Lean's module system: an imported theorem and
an unexposed proof-valued definition can both appear as axioms in the exported environment.
Elaboration checks name visibility and proposition types; the original-kind audit distinguishes
theorems from proof definitions and actual axioms. Bibliography keys are checked against the
current bibliography by the Python validator, rather than frozen when a Lean module is compiled.

## What the references mean

- **`recorded`**: the collector inspected the Lean statement and copied its citation and source
  identifier/locator from existing repository documentation. This is not a new independent
  check against the original paper. Generated `source_theorem` and `locator` fields are nullable;
  null corresponds to the explicit Lean `unverified` marker.
- **`agent_reviewed`** / **`external_agent_reviewed`**: a non-author agent (within or outside the
  authoring fleet) checked the statement and opened definitions against the cited source and
  recorded the tier and evidence using `review` and `reviewNote`. Agent review is never classified
  as `human_reviewed`.
- **`human_reviewed`**: a human reviewer verified the statement, opened definitions and locator
  against the pinned primary source, recorded in `reviewNote`.

Reference integrity proves neither mathematical correspondence nor completeness. A result's
hypotheses and model limits remain authoritative. Probability bounds do not imply certified native
runtime, and conditional results are not unconditional endpoints.

An entry that cites a source theorem lists theorems that state that result
([faithful headlines](../AGENTS.md#faithful-headlines)). The scope note describes the formal
setting of a faithful statement; it does not excuse a gap between the listed theorem and the
cited result. A stand-in—such as a helper that assumes a property of its own reduction, or a
bound for parameters chosen after the adversary—never occupies the cited result's entry (if a
step is listed at all, its own title and `theorem` field say it is a step of that result), and
original results are not registered as proofs of a nearby source theorem. A published theorem
enters the inventory only after a non-author working in a separate context, who may be an agent
of the authoring fleet, has checked its statement against the source and recorded who checked and
what was read ([review cycle](../AGENTS.md#review-cycle)).

## Published views and remaining collection work

The nightly **API documentation** workflow builds `CslibFrontierResults` and publishes a
browsable, searchable [Result explorer](https://www.cslib.io/cslib-frontier/viz/results.html)
(filtering by area, canonical topic, model, assurance/review status, and free-text search over
titles, theorems, authors, paper titles, bibliography keys, assumptions, docstrings, and scope,
with direct API documentation and `#L` source links, formatted `references.bib` citations, and an
interactive prerequisite/downstream result DAG), alongside the
[Books page](https://www.cslib.io/cslib-frontier/viz/textbooks.html) and site-wide search on the
[project site](https://www.cslib.io/cslib-frontier/). CLI views grouped by canonical topic
(`--markdown`) or bibliography key (`--papers`) are generated by
[results_registry.py](../scripts/results_registry.py).

Remaining collection and verification work tracked under
[#2012](https://github.com/cslib-community/cslib-frontier/issues/2012) includes expanding
coverage across remaining library areas (algorithms, data structures, cryptography, proof
complexity, circuit bounds, communication, probability, and descriptive complexity), verifying
remaining `.recorded` entries and `unverified` source locators against pinned primary sources,
independent human source audits (`humanReviewed`), and any dedicated papers-by-result web
grouping. Passing compilation and reference checks does not complete these objectives.

The original [accepted-certificate measure example](../CslibFrontier/Computability/Circuit/Boolean/FormalComplexityMeasure/Certificate.lean)
is registered with `original := true` and `sources := []` as `accepted-certificate-measure` in
[Original.lean](../CslibFrontierResults/Entries/Original.lean): a singleton has measure `n` while
at least half the truth tables have measure zero, explaining why the additive `-n` in
Razborov–Rudich Theorem 5.1(b) cannot simply be omitted as in the 2007 Arora–Barak draft's
Theorem 22.3. It is not registered as a proof of either source theorem; the corrected density
amplification endpoint remains open under [#4711](https://github.com/cslib-community/cslib-frontier/issues/4711).
