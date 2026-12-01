# Arora–Barak draft coverage audit

Audit and checked client: Christian Reitwiessner, with Codex assistance.

The 2026-11-17 space-measure analysis ([#5924](https://github.com/cslib-community/cslib-frontier/issues/5924))
reclassifies rows 3.2, 4.3, 4.11 and 5.12 as source issues with covered visited-cell endpoints:
under the draft's ever-nonblank measure every decidable problem runs in constant space.

The 2026-11-16 HAVE-row recheck against `c6ebd6bd86` (`origin/main`) updates 11 numbered
rows to Covered, including six corrected source statements. Row 21.2 stays Unverified: its
source is unwritten. Row 4.11 now retains only the space-measure gap. Source inspection only;
no Lean build was run. Other snapshot dispositions are unchanged.

This is a growing statement-level audit under [#4711](https://github.com/cslib-community/cslib-frontier/issues/4711),
not a completeness claim for the book or library. The scope includes exercises that establish
new theory; routine practice is excluded. Its source is the
[public web draft dated 2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf)
(489 PDF pages; SHA-256 `da0881782a35bde6a0779a2eb1a8d480f39fbddf70bbb92824d1dc5550a033b2`).
Numbers and printed pages below belong to that draft, not the published edition.
The initial automatic extraction found 245 distinct numbered result headings across chapters
1–22; only the chapter-specific records below have been checked to the stated extent.

The results registry remains [Entries.lean](../CslibFrontierResults/Entries.lean). This audit
records absent endpoints, model differences and source problems that a positive-result registry
cannot express by pointing at a theorem. A nearby theorem is not counted as full coverage.

## Coverage summary

Snapshot: `979cf21b13` (`origin/main`, 2026-11-29). Exact counts parsed across `results/arora-barak-2007.md` and `results/arora-barak-2007-exercises.md` by `tools/viz/audits.py`:

| Kind | Total | Formalizable | Covered | Source-corrected | Partial | Source issue | Not located | Not reusable | Covered (% formalizable) | Not reusable (%) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Definition | 124 | 123 | 99 | 3 | 13 | 0 | 8 | 1 | 82.9% | 0.8% |
| Theorem | 154 | 154 | 76 | 12 | 42 | 5 | 18 | 0 | 57.1% | 0.0% |
| Lemma | 97 | 97 | 47 | 3 | 33 | 5 | 9 | 0 | 51.5% | 0.0% |
| Exercise | 265 | 226 | 118 | 0 | 24 | 41 | 43 | 39 | 52.2% | 14.7% |
| **All** | **640** | **600** | **340** | **18** | **112** | **51** | **78** | **40** | **59.7%** | **6.2%** |

*(Note: 1 item is classified `Other` / `Unverified` — row 21.2, whose draft statement is literally "To be written.")*

**Why 6.2% (40/640) is classified `Not reusable`:** Of the 40 items classified `Not reusable`, 39 are routine end-of-chapter practice exercises (`R` in [arora-barak-2007-exercises.md](arora-barak-2007-exercises.md)) — comprising calculus/asymptotic drills, informal puzzles or essay prompts (e.g., 1 §3 sculpture riddle, 2 §6 ZF proof essay, 13 §5 composite-modulus essay, 17 §5 discussion prompt), open research prompts with no fixed endpoint (12 §8(b), 12 §12(b)), fixed small-matrix drills (20 §2), and worked examples or trivial definitional unfoldings not reused by the theory — plus 1 informal motivating definition (`Definition 6.18`, "efficient parallel algorithms" on an unspecified parallel computer, immediately replaced by formal `NC` in `Definition 6.21`). Every `Not reusable` item carries an explicit rationale; all theorems (0.0% not reusable) and lemmas (0.0% not reusable) remain in the formalizable denominator.

## Chapter 1: the computational model

Snapshot for chapters 1–5: `b91d5151fd7dc665a5e3efcb466077caf44e690d` on 2026-11-12,
with CSLib pin `ee99dd30bd1a9f466c25a51b39a5cb0bfe4d2342`.
The six result headings in Chapter 1 were checked in the PDF, including its appendix;
references to earlier results in exercises are not additional results.
The same PDF heading scan for chapters 2–5 found respectively 13, 6, 8 and 8 results
(41 total across these five chapters). The scan checked the small-cap heading style and
surrounding text; Figure 2.4's theorem labels are cross-references, not extra headings.
Printed pages are PDF pages minus 16 throughout this range.

The correspondence used below is the native finite-state multitape model, with explicit
encodings `α ↪ List Bool`, a read-only input, write-only output, and work-tape space counted
separately from input length. Space counts **visited** work-tape positions, including blank
cells; the draft counts positions that are ever nonblank (Definition 4.1, printed 76 / PDF 92).
Under the draft's measure every decidable problem is decided in constant space, so this audit
treats Definition 4.1 as a source issue and uses visited cells as the corrected convention; see
[ever-nonblank space collapses](#ever-nonblank-space-collapses).
The library's bidirectional work tapes and its output convention are not the draft's one-way tapes with a separate output tape. Class-level results are reported in this
native model; the precise constant-cost model conversions in 1.8, 1.9 and 1.11 are not assumed.
Resource classes absorb multiplicative and additive constants. Source inspection, not a fresh
Lean build or a whole-library proof/dependency audit, supplies this record. Searches checked the
named modules and neighboring APIs on this snapshot, pinned CSLib, and open and closed GitHub
issues/PRs. An endpoint not located is a qualified search result, not a proof of absence under
all possible equivalent formulations. Declaration names below are in `Cslib.Complexity` unless
qualified otherwise.

### Ever-nonblank space collapses

`Turing.MultiTapeTM.HeadCounter.exists_fixed_support_computes` in
[HeadCounters/Simulation.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/HeadCounters/Simulation.lean)
simulates every finite-state binary machine with $k$ work tapes by a finite-state machine with
$2k+1$ work tapes that computes the same outputs and whose only ever-nonblank work cells, at every
time and on every input, are the origins of its tapes. It runs the head counters of
`HeadCounter.step_cfg` and `run_support` in
[HeadCounters.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/HeadCounters.lean):
each simulated tape is two base-three numbers in head positions over fixed origin markers, pushed
and popped by zero-tested transfer loops through a scratch counter, and the input head moves as the
simulated one. The draft's model allows exactly this: every head moves left, right or stays, a step
may rewrite the scanned symbol by itself (so a blank stays blank), and every work tape starts with
a start symbol in its first cell (printed pp. 15–17 / PDF pp. 31–33). Under Definition 4.1 the
simulator is charged at most $2k+1$ work cells plus the output tape's start symbol and answer bit,
independently of the input. So for every $s\ge1$ the draft's $\mathrm{SPACE}(s)$, and hence
$\mathrm{NSPACE}(s)$, contains every decidable problem, transferring native deciders under the
model correspondence above; as all nondeterministic branches must halt, both contain only
decidable problems.

- **Printed statements false under Definition 4.1** (rows marked source issue). Theorem 4.3:
  `Cslib.Complexity.exists_notMem_E_fixed_support_decider` in
  [Space/Nonblank.lean](../CslibFrontier/Computability/Complexity/Classes/Space/Nonblank.lean)
  gives a problem outside $\mathrm{E}$ in the draft's $\mathrm{SPACE}(n+1)$; $n+1$ is
  space-constructible and exceeds $\log n$. Theorem 3.2: the draft's $\mathrm{SPACE}(n+1)$ and
  $\mathrm{SPACE}((n+1)^2)$ coincide. Theorems 4.11 and 5.12: a problem in
  $\mathrm{EXPSPACE}\setminus\mathrm{PSPACE}$ lies in the draft's $\mathrm{PSPACE}$, but it neither
  reduces to TQBF in polynomial time nor lies in $\mathrm{AP}$
  ([checked clients](../CslibFrontierTests/HeadCounterSimulation.lean)). Claim 4.4's bound of
  $2^{cS(n)}$ configurations also fails: a halting deterministic run never repeats a
  configuration, so the decider of the 4.3 counterexample would otherwise halt within
  $2^{O(n)}$ steps.
- **Degenerate statements.** Results 4.12, 4.15, 4.16 and 4.19 stay true under Definition 4.1,
  but only because the classes involved consist of all decidable problems; their printed proofs
  rely on Claim 4.4. They have no counterexample and are not source issues. For 4.16 this is
  under the intended completeness notion: the printed definition (printed p. 85 / PDF p. 101)
  reverses the reduction direction, while its proof uses the standard one. The native
  visited-cell theorems are the intended statements.
- **Time-bounded classes.** $\mathrm{TISP}$ (printed p. 96 / PDF p. 112) and the randomized space
  classes of §7.10 (printed pp. 129–130 / PDF pp. 145–146) also bound the running time, which caps
  head travel, so the collapse does not apply to them.

The corrected convention counts visited work-tape cells (`Turing.MultiTapeNTM.RunPath.space`), in
line with Figure 4.1's caption, "Only cells used in the read/write tapes count toward the space
bound" (printed p. 75 / PDF p. 91). On blank-initialized work tapes every ever-nonblank cell was
visited, so native space upper bounds also bound the draft's measure (as used in 4.18). The
nonhalting witness `HeadCounter.exists_unbounded_visited_fixed_support`
([#5927](https://github.com/cslib-community/cslib-frontier/pull/5927)) shows the same
storage at machine level; [#5924](https://github.com/cslib-community/cslib-frontier/issues/5924)
records the analysis.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 1.8, alphabet reduction | Lemma | 19 / 35 | **Endpoint not located.** The machine and encoding APIs permit finite alphabets, but no inspected compiler establishes the draft's same-tape-count simulation over $\{0,1,\square,\triangleright\}$ within $4\lceil\log |\Gamma|\rceil T$ steps. Starting complexity classes with binary machines does not prove alphabet invariance. |
| 1.9, single work tape | Lemma | 20 / 36 | **Endpoint not located.** No inspected multitape/single-tape bridge certifies one work tape plus separate input/output and the bound $5kT^2$. Single-tape crossing-sequence results concern a different input/output model. [#800](https://github.com/cslib-community/cslib-frontier/issues/800) owns universal-simulation improvements; [#798](https://github.com/cslib-community/cslib-frontier/issues/798) is a Kolmogorov consumer, not this endpoint. |
| 1.11, folding bidirectional tapes | Lemma | 21 / 37 | **Endpoint not located.** Native tapes are already bidirectional. No conversion to the draft's one-way model with time $4T$ was located in the machine, tape or encoding modules. |
| 1.13, efficient universal TM | Theorem | 24 / 40 | **Partial.** `Turing.MultiTapeTM.Universal.computableInO_universal_nlogn` in [WindowedComplexity.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Universal/WindowedComplexity.lean) certifies a clocked interpreter, with time and space $O(N+(D+M+2)^6(t+1)(\log_2(t+1)+1))$: $N$ is the encoded triple length, $D$ the description length and $M$ the largest input symbol. For fixed binary machines this gives the intended clocked near-linear simulation. It does not itself supply the unclocked partial universal machine or the draft's exact tape conventions; [#800](https://github.com/cslib-community/cslib-frontier/issues/800) retains that work. The additional library space upper bound counts visited cells; it is not a conversion to the draft's ever-nonblank measure. |
| 1.16, an uncomputable Boolean function | Theorem | 25 / 41 | **Covered in the native model.** `Turing.MultiTapeTM.not_isDecidable_selfAcceptanceProblem` in [Halting.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Halting.lean) proves undecidability of self-acceptance of encoded native descriptions. Complementing its indicator gives the draft's diagonal Boolean function; no claim is made that the description encodings coincide. |
| 1.17, HALT undecidable | Theorem | 25 / 41 | **Covered in the native model.** `Turing.MultiTapeTM.not_isDecidable_haltingProblem` in [Halting.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Halting.lean), with input encoding `encPair encBits encBits`, is the two-input native halting endpoint. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 1.2, Definition 1.2 (Big-Oh notation) | Definition | 14 / 30 | **Covered.** `Turing.MultiTapeTM.BigOLe` in [BigOLe.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigOLe.lean) and Mathlib `Asymptotics.IsBigO` provide asymptotic upper-bound notation. |
| 1.4, Definition 1.4 (computing a function and running time) | Definition | 17 / 33 | **Covered in the native model.** `Turing.MultiTapeTM` and `Turing.MultiTapeTM.ComputableInTimeAndSpace` (pinned CSLib [Deterministic.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds.lean) via `ComputableInO`) formalize multitape computation and worst-case step bounds over explicit encodings. |
| 1.19, Definition 1.19 (the class DTIME) | Definition | 27 / 43 | **Covered.** `Cslib.Complexity.DTIME` in [Time.lean](../CslibFrontier/Computability/Complexity/Classes/Time.lean) defines deterministic time-bounded language classes up to constant factors on explicit encodings. |
| 1.20, Definition 1.20 (the class P) | Definition | 27 / 43 | **Covered.** `Cslib.Complexity.P` in [P.lean](../CslibFrontier/Computability/Complexity/Classes/P.lean) defines deterministic polynomial-time decidable languages. |


### What the existing API establishes

- The clocked near-linear interpreter is a certified computation, not merely a recursive
  simulation function. Fixing the description and alphabet makes their overhead constant;
  letting descriptions grow with input length does not, which matters for Chapter 3.
- The native undecidability results quantify over all finite-state machines and arbitrary
  time/space bounds. They do not supply the quantitative model conversions in the first three rows.

## Chapter 2: NP and NP-completeness

Snapshot and model conventions are those recorded in Chapter 1. All 13 numbered result
headings were checked in the PDF. The library's `NP` uses fixed polynomial certificate lengths
and a native polynomial-time verifier on `encPair enc encBits`; its reductions carry both
encodings explicitly. CNFs use natural-number variable names and the named `encCNF` encoding.
The original source's formula-size measure is not automatically encoded bit length.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 2.3, $P\subseteq NP\subseteq EXP$ | Lemma | 41 / 57 | **Covered.** `P_subset_NP` in [Reduction.lean](../CslibFrontier/Computability/Complexity/Reduction.lean) and `NP_subset_EXP` in [Inclusions.lean](../CslibFrontier/Computability/Complexity/Classes/Inclusions.lean). `EXP` is the union of native $DTIME(2^{n^k})$; enlarging an exponent absorbs the draft's union over $c>1$ and constants. |
| 2.6, verifier/NTM characterization | Theorem | 42 / 58 | **Covered.** `mem_NP_iff_exists_mem_NTIME` in [Time.lean](../CslibFrontier/Computability/Complexity/Classes/Time.lean) gives $A\in NP\;enc\iff\exists k, A\in NTIME\;enc\;(n\mapsto n^k)$. The nondeterministic machines are native binary multitape machines, with all-branch time bounds. |
| 2.8, reductions and completeness | Theorem | 44 / 60 | **Covered.** `PolyTimeReducible.trans`, `NPComplete.P_eq_NP_of_mem_P` and `NPComplete.mem_P_iff` in [Reduction.lean](../CslibFrontier/Computability/Complexity/Reduction.lean). The NP-hard case follows from the same reduction-closure proof, without using membership in NP; the library expresses collapse uniformly over instance encodings. |
| 2.9, TMSAT NP-complete | Theorem | 44 / 60 | **Covered.** `TMSAT.npComplete` in [TMSAT.lean](../CslibFrontier/Computability/Complexity/Problems/TMSAT.lean). Instances are the structure `TMSATInstance` $(\alpha,x,1^n,1^t)$, encoded by `encTMSATInstance` with the description in `eDesc`, $x$ as raw bits and $n,t$ in unary. Membership asks for a witness of exactly $n$ bits on which the universal interpreter, run for $t$ steps on `frame x ++ u` (the `NP` pairing), has halted with output `[true]`; `TMSATInstance.accepts_desc_iff` gives the machine's own run on real descriptions. Hardness is for every `NP` problem with every instance encoding. [BoundedHalting.lean](../CslibFrontier/Computability/Complexity/Problems/BoundedHalting.lean) is the separate deterministic, binary-clock EXP-complete problem. |
| 2.10, Cook–Levin | Theorem | 45 / 61 | **Covered.** `CookLevin.SAT_npComplete` in [Completeness.lean](../CslibFrontier/Computability/Complexity/CookLevin/Completeness.lean) and `ThreeSAT_npComplete` in [ThreeSAT.lean](../CslibFrontier/Computability/Complexity/Problems/ThreeSAT.lean). The reductions are native polynomial-time, with `encCNF`; the three-CNF representation allows clauses of length at most three. No quasi-linear size/time bound follows. |
| 2.12, SAT NP-hard | Lemma | 46 / 62 | **Covered.** `CookLevin.SAT_npHard` in [Completeness.lean](../CslibFrontier/Computability/Complexity/CookLevin/Completeness.lean), through a constructed native verifier tableau reduction. This auxiliary lemma is separately formalized. |
| 2.14, CNF for every Boolean function | Lemma | 46 / 62 | **Covered (bound).** `CNF.exists_eval_eq_connectiveCount_le` in [TruthTable.lean](../CslibFrontier/Logics/Propositional/CNF/TruthTable.lean): every $f:(\mathrm{Fin}\,\ell\to\mathrm{Bool})\to\mathrm{Bool}$ has a CNF over the variables $\mathrm{Fin}\,\ell$ computing it with `connectiveCount` at most $\ell2^\ell$. The measure counts binary AND/OR symbols of the written formula: $k-1$ ORs per clause of $k$ literals and $m-1$ ANDs between $m$ clauses. The witness `CNF.ofTruthTable` also has at most $\ell2^\ell$ literal occurrences (`CNF.length_vars_ofTruthTable_le`). The heading's “size $\ell2^\ell$” is read as the upper bound its proof gives. |
| 2.15, SAT reduces to 3SAT | Lemma | 49 / 65 | **Covered.** `polyTimeReducible_SAT_ThreeSAT` in [ThreeSAT.lean](../CslibFrontier/Computability/Complexity/Problems/ThreeSAT.lean), with correctness `mem_ThreeSAT_toThreeSAT_iff` and polynomial-time construction. Fresh variables encode the long-clause splitting; satisfiability, rather than pointwise equality of assignments, is preserved. |
| 2.16, independent set NP-complete | Theorem | 50 / 66 | **Covered.** `IndependentSet_npComplete` in [IndependentSet.lean](../CslibFrontier/Computability/Complexity/Problems/IndependentSet.lean). Finite listed graphs and binary threshold use `encPair encGraph encNat`; the predicate asks for an independent subset of cardinality at least the threshold, equivalent to existence of one of exactly that size by taking a subset. The reduction uses literal occurrences rather than the draft's seven assignments per clause. |
| 2.17, integer programming NP-complete | Theorem | 52 / 68 | **Covered in the native model.** `Cslib.Complexity.RationalIntegerProgram.npComplete` in [RationalIntegerProgramming.lean](../CslibFrontier/Computability/Complexity/Problems/RationalIntegerProgramming.lean) proves NP-completeness for rational inequalities with nonnegative integer unknowns, matching the draft's domain. `enc` uses a unary variable count and explicit reduced signed-binary numerators / positive binary denominators. `satisfies_clearDenominators_iff` preserves each integer assignment; `computableInPolyTime_clearDenominators` certifies row-wise denominator clearing, including binary product sizes, and adds nonnegativity inequalities without new variables. NP membership reuses `IntegerProgram.mem_NP` and its polynomial-bit integer-solution theorem; hardness reuses the zero-one integer reduction. Rows are zero-padded/truncated to the declared dimension, with every supplied entry charged. [Checked clients](../CslibFrontierTests/RationalIntegerProgramming.lean); [#5967](https://github.com/cslib-community/cslib-frontier/issues/5967). |
| 2.18, directed Hamiltonian path NP-complete | Theorem | 52 / 68 | **Covered.** `DirHamPathAny_npComplete` in [AnyEndpoints.lean](../CslibFrontier/Computability/Complexity/Problems/Hamiltonian/AnyEndpoints.lean) is the draft's language of graphs with some Hamiltonian path (`mem_DirHamPathAny_iff`), on `encGraph`. **Empty-graph convention:** a path is a nonempty vertex list, so graphs without declared vertices are not members (`DirHamPathAny.notMem_of_vertices_eq_nil`). The bridge `polyTimeReducible_DirHamPath_DirHamPathAny` shifts labels by two and adds a source arc `0 → s+2` and a sink arc `t+2 → 1`; its output always has at least two vertices, so hardness does not depend on the convention. Hardness comes from the designated-endpoint `DirHamPath_npComplete` ([Directed.lean](../CslibFrontier/Computability/Complexity/Problems/Hamiltonian/Directed.lean), Sipser's diamond reduction), not from the draft's direct reduction from 3SAT. |
| 2.19, search from $P=NP$ | Theorem | 55 / 71 | **Covered.** `FNP_subset_FPSearch_of_NP_subset_P` and `FNP_subset_FPSearch_iff_SAT_mem_P` in [SearchToDecision.lean](../CslibFrontier/Computability/Complexity/Classes/TFNP/SearchToDecision.lean) produce an optional polynomial-time solution of any polynomially balanced, polynomial-time decidable witness relation. Apply to the original verifier and its exact-length certificate condition to retain that verifier's witnesses, rather than just some SAT assignment. The hypothesis is on the paired encoding (or uniformly all encodings). |
| 2.25, $EXP\ne NEXP\Rightarrow P\ne NP$ | Theorem | 57 / 73 | **Covered.** `EXP_eq_NEXP_of_P_eq_NP` in [Padding.lean](../CslibFrontier/Computability/Complexity/Classes/Padding.lean) is the contrapositive, with `P encBits = NP encBits` implying equality for every target encoding. Native costs of writing exponential unary padding are included. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 2.1, Definition 2.1 (the class NP) | Definition | 40 / 56 | **Covered.** `Cslib.Complexity.IsVerifier` and `Cslib.Complexity.NP` in [NP.lean](../CslibFrontier/Computability/Complexity/Classes/NP.lean) define polynomial-time certificate verifiers and `NP`. |
| 2.5, Definition 2.5 (NTIME) | Definition | 42 / 58 | **Covered.** `Cslib.Complexity.NTIME` in [Time.lean](../CslibFrontier/Computability/Complexity/Classes/Time.lean) defines nondeterministic time-bounded classes on native `Turing.MultiTapeNTM`. |
| 2.7, Definition 2.7 (reductions, NP-hardness and NP-completeness) | Definition | 43 / 59 | **Covered.** `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.NPHard`, and `Cslib.Complexity.NPComplete` in [Reduction.lean](../CslibFrontier/Computability/Complexity/Reduction.lean). |
| 2.21, Definition 2.21 (coNP) | Definition | 56 / 72 | **Covered (source corrected).** The draft prints $\mathrm{coNP}=\{L : \bar L\in\mathbf{P}\}$, a typo for $\bar L\in\mathrm{NP}$ (see exercise row 2 §20). `Cslib.Complexity.coNP` in [NP.lean](../CslibFrontier/Computability/Complexity/Classes/NP.lean) defines the corrected complement class $\{A \mid A^c \in \mathrm{NP}\}$. |
| 2.22, Definition 2.22 (coNP, alternative definition) | Definition | 56 / 72 | **Covered.** `Cslib.Complexity.PiP` at level `1` in [PH.lean](../CslibFrontier/Computability/Complexity/Classes/PH.lean) gives the universal-certificate characterization (`PiP_one_eq_coNP`). |
| 2.24, Definition 2.24 (EXP) | Definition | 57 / 73 | **Covered.** `Cslib.Complexity.EXP` in [EXP.lean](../CslibFrontier/Computability/Complexity/Classes/EXP.lean) defines $\bigcup_c \mathrm{DTIME}(2^{n^c})$. |


### What the existing API establishes

- Cook–Levin, TMSAT, three-SAT, independent set, and directed Hamiltonian path (with designated
  endpoints and without) have unconditional polynomial-time completeness results. They are not
  merely abstract reductions with an assumed efficient implementation.
- Example 2.23's TAUTOLOGY (printed p. 57 / PDF p. 73) is coNP-complete, with Boolean formulas
  taken as the quantifier-free `QBF ℕ` in the token encoding `encQBF` (`TAUTOLOGY_coNPComplete` in
  [Tautology.lean](../CslibFrontier/Computability/Complexity/Problems/Tautology.lean)). Hardness
  again uses a constructed native polynomial-time reduction, from `UNSAT`.
- The zero-one integer-programming theorem does not prove the draft's general integer-programming
  NP membership. The draft's “clearly in NP” suppresses the small-solution theorem needed there.
- [#4225](https://github.com/cslib-community/cslib-frontier/issues/4225) owns the small-formula
  Cook–Levin strengthening and records later local-computability/generation milestones needed
  by fine-grained consumers; current polynomial completeness
  does not settle the SAT time–space claim in Chapter 5.

Recount of the 13 numbered Chapter 2 rows above: 13 Covered, 0 Partial, 0 Endpoint not
located, 0 Source issue and 0 Unverified (including the stated native-model qualifications).

## Chapter 3: diagonalization and hierarchies

Snapshot and native-model conventions are those recorded in Chapter 1. All six numbered
results were checked in the PDF. Constructibility in the library is an explicit computational
predicate, not an assumed textbook clock: time constructibility computes a binary value within
$O(f(n))$, while space constructibility supplies the space-bounded clock construction.
The draft's admissibility lower bounds must remain visible when comparing these predicates.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 3.1, deterministic time hierarchy | Theorem | 66 / 82 | **Partial.** `exists_DTIME_ssubset_DTIME_polylog` in [TimePolylog.lean](../CslibFrontier/Computability/Complexity/Classes/Hierarchy/TimePolylog.lean) proves separation for a sufficiently large fixed polylogarithmic gap, assuming $n\le f(n)$. It does not give every $f\log f=o(g)$ gap. [#4211](https://github.com/cslib-community/cslib-frontier/issues/4211) owns that precise strengthening under [#1572](https://github.com/cslib-community/cslib-frontier/issues/1572) and [#800](https://github.com/cslib-community/cslib-frontier/issues/800). Near-linear simulation of each fixed machine alone does not remove the description-size overhead in the diagonal. |
| 3.2, deterministic space hierarchy | Theorem | 66 / 82 | **Source issue; corrected endpoint covered.** Under Definition 4.1 the printed strict inclusion fails: by `Turing.MultiTapeTM.HeadCounter.exists_fixed_support_computes`, every problem in the draft's $\mathrm{SPACE}(g)$ has a decider charged a constant number of ever-nonblank cells, so it lies in $\mathrm{SPACE}(f)$ for every $f\ge1$; the space-constructible $f(n)=n+1$ and $g(n)=(n+1)^2$ give equal classes ([collapse](#ever-nonblank-space-collapses)). Corrected (visited-cell) endpoint: `DSPACE_ssubset_DSPACE` in [Space.lean](../CslibFrontier/Computability/Complexity/Classes/Hierarchy/Space.lean) assumes space-constructible $g$, pointwise $\log_2 n\le g(n)$, and $\forall c,\forall^\infty n,\;cf(n)+c\le g(n)$. The latter is the natural-valued domination form of the admissible $f=o(g)$ gap. Constructibility of $f$ is not needed. The logarithmic-space extension sought in [#4090](https://github.com/cslib-community/cslib-frontier/issues/4090) is present at this snapshot; that issue also tracks nondeterministic space. Both `DSPACE` and space constructibility here use visited cells. |
| 3.3, nondeterministic time hierarchy | Theorem | 67 / 83 | **Partial.** `NTIME_pow_ssubset_NTIME_pow` in [NondeterministicPolynomial.lean](../CslibFrontier/Computability/Complexity/Classes/Hierarchy/NondeterministicPolynomial.lean) separates integer polynomial degrees $1\le a<b$. It is not the general $f(n+1)=o(g(n))$ endpoint or the draft's fractional-power example. [#4213](https://github.com/cslib-community/cslib-frontier/issues/4213) owns the sharp hierarchy and its transcript-checker prerequisites. |
| 3.4, Ladner | Theorem | 68 / 84 | **Covered.** `Ladner.exists_NP_not_P_not_npComplete` in [Ladner.lean](../CslibFrontier/Computability/Complexity/Classes/Ladner.lean) produces a bit-string language in NP, outside P and not NP-complete, assuming $P\;enc\ne NP\;enc$ for an instance encoding. Native costs of the delayed-diagonal padding construction are proved. |
| 3.8, oracle query and polynomial oracle lowness | Lemma | 70 / 86 | **Covered.** `mem_PWithOracle_compl_self` in [Lowness.lean](../CslibFrontier/Computability/Complexity/Classes/Oracle/Lowness.lean) specializes to encoded UNSAT with encoded SAT oracle. `PWithOracle_eq_P` in [PolyTime.lean](../CslibFrontier/Computability/Complexity/Classes/Oracle/PolyTime.lean) handles every bit-language oracle in P. The oracle model charges for native query construction and treats the reply as one oracle operation. |
| 3.9, Baker–Gill–Solovay | Theorem | 71 / 87 | **Covered.** `baker_gill_solovay` in [Collapse.lean](../CslibFrontier/Computability/Complexity/Classes/Oracle/Collapse.lean) supplies both oracles. The equality oracle is encoded TQBF (PSPACE-complete), rather than the proof sketch's EXPCOM. The separation uses a native oracle diagonal and the unary length language, as in the draft. The auxiliary TQBF oracle is complete for native visited-cell PSPACE; this does not identify it with the draft's ever-nonblank PSPACE. The stated P/NP oracle-existence endpoint itself has no space parameter and remains covered. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 3.6, Definition 3.6 (oracle Turing machines) | Definition | 70 / 86 | **Covered in the native oracle model.** `Cslib.Complexity.WordQueryComp`, `Cslib.Complexity.PolyTimeOracleProgram`, and `Cslib.Complexity.ComputableInPolyTimeWithOracle` in [Oracle.lean](../CslibFrontier/Computability/Complexity/Classes/Oracle.lean) formalize adaptive polynomial-time oracle computation with unit-cost queries. |
| 3.7, Definition 3.7 (relativized P^O and NP^O) | Definition | 70 / 86 | **Covered.** `Cslib.Complexity.PWithOracle` and `Cslib.Complexity.NPWithOracle` in [Oracle.lean](../CslibFrontier/Computability/Complexity/Classes/Oracle.lean) define relativized `P` and `NP`. |


### What the existing API establishes

- The native visited-cell space hierarchy reaches logarithmic space; the general sharp time hierarchies remain
  distinct objectives. Integer polynomial time separation does not establish fractional or
  arbitrary constructible gaps.
- The relativization endpoints use actual oracle-computation predicates. No identification of
  arbitrary oracle access with an ordinary computable function is assumed.

## Chapter 4: space complexity

Snapshot and model conventions are those recorded in Chapter 1. All eight numbered results
were checked in the PDF. In 4.18 the PDF's bar means the **complement** of PATH; text extraction
loses it. Configurations include the read-only input-head position, so a general configuration
count contains a factor depending on input length; the usual $s\ge\log n$ lower bound absorbs it.

There is a separate space-measure mismatch: draft Definition 4.1 (printed 76 / PDF 92)
counts work-tape locations that contain a nonblank symbol at some point. Pinned CSLib's
[`Space.lean`](https://github.com/leanprover/cslib/blob/ee99dd30bd1a9f466c25a51b39a5cb0bfe4d2342/Cslib/Computability/Machines/Turing/MultiTape/Space.lean)
defines `Turing.MultiTapeNTM.RunPath.visitedByTapeHead` as the finite set of head positions
on a path, `spaceUsedByTape` as its cardinality, and `space` as the sum over work tapes.
Initial and final configurations count; repeated visits count once per tape; input and output
tapes are excluded. The local deterministic bridge `Turing.MultiTapeTM.runsInSpace_iff` in
[Run.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Run.lean) bounds every
run prefix with this same measure. Nondeterministic space bounds every computation path.
Traversing arbitrarily many blank cells without writing separates these machine-level
measures, and under the draft's measure every decidable problem is decided in constant space
([ever-nonblank space collapses](#ever-nonblank-space-collapses)). Rows whose printed statements
fail under Definition 4.1 are source issues with visited-cell corrected endpoints; rows that hold
only degenerately stay partial. Membership upper bounds transfer in the other direction:
on blank-initialized work tapes every ever-nonblank cell was visited, so the draft's measure
is at most the native measure, with no overhead (as used in 4.18).


| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 4.3, time/space inclusions | Theorem | 76 / 92 | **Source issue; corrected endpoint covered.** Counterexample under Definition 4.1: `Cslib.Complexity.exists_notMem_E_fixed_support_decider` in [Space/Nonblank.lean](../CslibFrontier/Computability/Complexity/Classes/Space/Nonblank.lean) decides a problem outside $\mathrm{E}=\bigcup_k\mathrm{DTIME}(2^{kn})$ with only the tape origins ever nonblank, so it lies in the draft's $\mathrm{SPACE}(n+1)$ but not in $\mathrm{DTIME}(2^{O(n+1)})$; $S(n)=n+1$ is space-constructible and exceeds $\log n$ ([collapse](#ever-nonblank-space-collapses)). Corrected (visited-cell) endpoint: `DTIME_subset_DSPACE` in [Space/Time.lean](../CslibFrontier/Computability/Complexity/Classes/Space/Time.lean), `Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_decidesInSpace` in [Nondeterministic.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Nondeterministic.lean) (the deterministic-to-nondeterministic inclusion, not a separately named class lemma), and `exists_mem_DTIME_of_mem_NSPACE_of_log2_le` in [DeterministicTime.lean](../CslibFrontier/Computability/Complexity/Classes/Space/Nondeterministic/DeterministicTime.lean) give the full chain for pointwise $\log_2 n\le s(n)$. The exponential-time constant depends on the machine. Constructibility is not needed for this upper bound. All space classes in this chain use visited cells. |
| 4.4, configuration count and local CNF | Lemma | 77 / 93 | **Partial.** The native configuration graph and `vertexID_lt_pow_of_runsInSpace` / `length_vertexID_le_of_runsInSpace` in [Bounds.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/LogSpace/ConfigurationGraph/Bounds.lean) explicitly bound logspace configuration codes. General space-to-time counting also underlies 4.3. The draft additionally requires a CNF of size $O(S(n))$ expressing a **single edge** for arbitrary admissible $S$. TQBF's polynomial-time edge-test tableau does not certify that linear-size CNF; this auxiliary endpoint was not located separately. These code/count bounds assume visited-cell space, which also controls head displacement. Under Definition 4.1 the count of the first part is false: the decider of 4.3's counterexample would otherwise halt within $2^{O(n)}$ steps ([collapse](#ever-nonblank-space-collapses)). |
| 4.11, TQBF PSPACE-complete | Theorem | 81 / 97 | **Source issue; corrected endpoint covered.** Under Definition 4.1 TQBF is not hard for the draft's $\mathrm{PSPACE}$: a problem in $\mathrm{EXPSPACE}\setminus\mathrm{PSPACE}$ (`PSPACE_ssubset_EXPSPACE`) has a decider with only the tape origins ever nonblank, but it does not reduce to TQBF in polynomial time, since native $\mathrm{PSPACE}$ contains TQBF and is closed under these reductions (`PolyTimeReducible.mem_PSPACE`; [checked client](../CslibFrontierTests/HeadCounterSimulation.lean), [collapse](#ever-nonblank-space-collapses)). Corrected (visited-cell) endpoint: `TQBF_pspaceComplete` in [Space/TQBF.lean](../CslibFrontier/Computability/Complexity/Classes/Space/TQBF.lean) covers true closed formulas under token encoding `encQBF`. `TQBFCNF_pspaceComplete` in [Prenex.lean](../CslibFrontier/Computability/Complexity/Classes/Space/TQBF/Prenex.lean) closes the syntax gap: true closed prenex-CNF formulas are PSPACE-complete under `encPrenexCNF`. The draft restricts to prenex formulas (p. 80 / PDF 96, footnote 1), without requiring a CNF matrix; the stronger restriction suffices for hardness. Membership and hardness use native visited-cell polynomial space. |
| 4.12, Savitch | Theorem | 82 / 98 | **Partial (degenerate source class).** `NSPACE_subset_DSPACE_sq` in [Savitch.lean](../CslibFrontier/Computability/Complexity/Classes/Space/Nondeterministic/Savitch.lean) assumes $\forall n,\log_2 n\le s(n)$ and proves $NSPACE(s)\subseteq DSPACE(s^2)$. It drops constructibility, and `mem_DSPACE_sq_of_recognizesInSpace` even admits nonhalting recognition branches. It establishes workspace, not a simultaneous fast running-time bound. Both the nondeterministic input class and deterministic squared-space output use visited cells. Under Definition 4.1 the printed statement holds only degenerately, because the classes involved consist of all decidable problems ([collapse](#ever-nonblank-space-collapses)); it has no counterexample, while its printed proof relies on Claim 4.4, which fails. The native visited-cell theorem is the intended statement; the literal reading is the only remaining gap. |
| 4.15, logspace reduction composition | Lemma | 84 / 100 | **Partial (degenerate source class).** `LogSpaceReducible.trans` and `LogSpaceReducible.mem_L` in [LogSpace.lean](../CslibFrontier/Computability/Complexity/Classes/LogSpace.lean). The library uses native logspace functions with explicit input/output encodings and recomputation for composition; it does not store a polynomial-size intermediate output in logarithmic work space. The reduction functions and `L` use visited-cell workspace. Under Definition 4.1, implicitly logspace computable functions (Definition 4.14) are the computable polynomially bounded ones. Under Definition 4.1 the printed statement holds only degenerately, because the classes involved consist of all decidable problems ([collapse](#ever-nonblank-space-collapses)); it has no counterexample, while its printed proof relies on Claim 4.4, which fails. The native visited-cell theorem is the intended statement; the literal reading is the only remaining gap. |
| 4.16, PATH NL-complete | Theorem | 85 / 101 | **Partial (degenerate source class).** `STCON.logSpaceComplete` in [Completeness.lean](../CslibFrontier/Computability/Complexity/Problems/STCON/Completeness.lean). Instances have a positive vertex count, designated vertices and a Boolean adjacency matrix, encoded with unary size/endpoints and matrix bits by `encSTCON`. Reachability allows a zero-step path, so $s=t$ accepts. These conventions exclude malformed/zero-vertex encodings. Membership and completeness are for visited-cell `NL` and visited-cell logspace reductions. Exercise 4 §4 (strongly connected digraphs, `StronglyConnected.logSpaceComplete`) reduces from this theorem and carries the same qualification. Under Definition 4.1 every decidable problem reduces to every nontrivial one, since implicitly logspace computable functions (Definition 4.14) are the computable polynomially bounded ones. The printed completeness definition (printed p. 85 / PDF p. 101) reverses the reduction direction, while the proof uses the standard direction; with that source correction, under Definition 4.1 the statement holds only degenerately, because the classes involved consist of all decidable problems ([collapse](#ever-nonblank-space-collapses)); it has no counterexample, while its printed proof relies on Claim 4.4, which fails. The native visited-cell theorem is the intended statement; the literal reading is the only remaining gap. |
| 4.18, complement of PATH in NL | Theorem | 87 / 103 | **Covered in the native model.** `STCON.compl_mem_NL` in [Completeness.lean](../CslibFrontier/Computability/Complexity/Problems/STCON/Completeness.lean). The complement is within the well-formed `STCONInstance` domain and uses the same encoding as 4.16. Native inductive counting supplies complementation, not an unbounded external certificate checker. On blank-initialized work tapes every ever-nonblank cell was visited, so this membership upper bound also bounds the draft's ever-nonblank space with no overhead; no reverse measure conversion is needed. The shared native tape-model qualification still applies. |
| 4.19, NSPACE closed under complement | Theorem | 88 / 104 | **Partial (degenerate source class).** `NSPACE_eq_coNSPACE` in [Nondeterministic.lean](../CslibFrontier/Computability/Complexity/Classes/Space/Nondeterministic.lean), for pointwise $\log_2 n\le s(n)$, without constructibility. The numerical hypothesis admits the draft's constructible $S>\log n$ bounds after finite-length/rounding adjustments. Both sides use visited-cell space. Under Definition 4.1 the printed statement holds only degenerately, because the classes involved consist of all decidable problems ([collapse](#ever-nonblank-space-collapses)); it has no counterexample, while its printed proof relies on Claim 4.4, which fails. The native visited-cell theorem is the intended statement; the literal reading is the only remaining gap. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 4.1, Definition 4.1 (space-bounded computation) | Definition | 76 / 92 | **Covered (source corrected).** The draft's ever-nonblank work-cell count collapses `SPACE(s)` to all decidable problems (`Turing.MultiTapeTM.HeadCounter.exists_fixed_support_computes` in [HeadCounters/Simulation.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/HeadCounters/Simulation.lean); see [ever-nonblank space collapses](#ever-nonblank-space-collapses)). `Cslib.Complexity.DSPACE` in [Space/Basic.lean](../CslibFrontier/Computability/Complexity/Classes/Space/Basic.lean) and `Cslib.Complexity.NSPACE` in [Space/Nondeterministic.lean](../CslibFrontier/Computability/Complexity/Classes/Space/Nondeterministic.lean) implement the corrected visited-work-cell measure. |
| 4.5, Definition 4.5 (PSPACE and NPSPACE) | Definition | 78 / 94 | **Covered (visited-cell space).** `Cslib.Complexity.PSPACE` and `Cslib.Complexity.NPSPACE` in [Space.lean](../CslibFrontier/Computability/Complexity/Classes/Space.lean). |
| 4.8, Definition 4.8 (PSPACE-hardness and PSPACE-completeness) | Definition | 79 / 95 | **Covered (visited-cell space).** `Cslib.Complexity.PSPACEHard` and `Cslib.Complexity.PSPACEComplete` in [Space.lean](../CslibFrontier/Computability/Complexity/Classes/Space.lean). |
| 4.14, Definition 4.14 (logspace reduction) | Definition | 84 / 100 | **Covered (visited-cell space).** `Turing.MultiTapeTM.ComputableInLogSpace` in [Complexity/LogSpace.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/LogSpace.lean) and `Cslib.Complexity.LogSpaceReducible` in [Classes/LogSpace.lean](../CslibFrontier/Computability/Complexity/Classes/LogSpace.lean). |
| 4.17, Definition 4.17 (NL, read-once certificate definition) | Definition | 86 / 102 | **Partial.** `Cslib.Complexity.NL` in [Classes/LogSpace.lean](../CslibFrontier/Computability/Complexity/Classes/LogSpace.lean) defines `NL` via nondeterministic logspace machines; a separate read-once certificate tape verifier predicate matching 4.17 directly is not separately exported (see row 4.18). |


### What the existing API establishes

- General Savitch and nondeterministic-space complementation are stronger than just the
  polynomial-space or NL corollaries. Their hypotheses use visited-cell workspace, the corrected convention.
- General-syntax TQBF completeness, `SPACETM` completeness (`SPACETM.pspaceComplete` in
  [SPACETM.lean](../CslibFrontier/Computability/Complexity/Problems/SPACETM.lean), Exercise 4 §3),
  and PATH completeness have certified native reductions. None of these theorems
  by itself proves every formula-size assertion about configurations used in the draft's proofs.

## Chapter 5: the polynomial hierarchy and alternations

Snapshot and model conventions are those recorded in Chapter 1. All eight numbered headings
were checked in the PDF, including Claims 5.14.1 and 5.14.2. `SigmaP`/`PiP` use bounded
alternating verifier blocks; `AP` is machine-based. The separate `SigmaTwoTIME` API is a
linear-time verifier with existential/universal certificates above a time-dependent length
threshold. Its quantitative results must not be silently identified with an arbitrary
bounded-alternation ATM characterization. Fractional powers in this chapter require explicit
natural-valued rounding when turned into Lean resource functions.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 5.6, PH collapse | Theorem | 93 / 109 | **Covered.** `exists_mem_SigmaP_encBits_preimage` and `exists_mem_PiP_encBits_preimage` in [Collapse.lean](../CslibFrontier/Computability/Complexity/Classes/PH/Collapse.lean) express every encoded `SigmaP k enc` or `PiP k enc` problem as the preimage `enc ⁻¹' B` of a raw-word language on `encBits`, transferring fixed-domain `encBits` hypotheses (`PiP k encBits = SigmaP k encBits`, `SigmaP (k + 1) encBits = SigmaP k encBits`, `NP encBits = coNP encBits`, `P encBits = NP encBits`) to every instance encoding (`PH_eq_SigmaP_of_PiP_encBits_eq_SigmaP`, `PH_eq_SigmaP_of_SigmaP_succ_encBits_eq_SigmaP`, `PH_eq_NP_of_NP_encBits_eq_coNP`, `PH_eq_P_of_P_encBits_eq_NP`; [checked clients](../CslibFrontierTests/ThreeSATCollapse.lean), [#5449](https://github.com/cslib-community/cslib-frontier/issues/5449)). |
| 5.7, PH-completeness forces collapse | Lemma | 94 / 110 | **Covered.** `PHHard`, `PHComplete` in [Reduction.lean](../CslibFrontier/Computability/Complexity/Classes/PH/Reduction.lean), `TMSigmaSAT.sigmaPComplete` in [TMSigmaSAT.lean](../CslibFrontier/Computability/Complexity/Problems/TMSigmaSAT.lean), and `PHComplete.exists_forall_PH_eq_SigmaP`, `SigmaPComplete.phComplete_of_forall_PH_eq_SigmaP`, `exists_phComplete_iff_exists_forall_PH_eq_SigmaP`, `exists_phComplete_iff_exists_PH_encBits_eq_SigmaP`, and `exists_phComplete_iff_exists_PiP_encBits_eq_SigmaP` in [Complete.lean](../CslibFrontier/Computability/Complexity/Classes/PH/Complete.lean), with [checked clients](../CslibFrontierTests/ThreeSATCollapse.lean) ([#5449](https://github.com/cslib-community/cslib-frontier/issues/5449)). |
| 5.9, bounded quantified SAT | Theorem | 94–95 / 110–111 | **Covered.** `SigmaSAT_sigmaPComplete` and `PiSAT_piPComplete` in [QuantifiedSAT/Completeness.lean](../CslibFrontier/Computability/Complexity/Problems/QuantifiedSAT/Completeness.lean) prove the formula-level families complete at every positive level (Exercise 5 §1), with `QBF ℕ`, `encQBF`, arbitrary quantifier-free matrices, native polynomial-time verifiers, and hardness for every source encoding. Empty blocks allow shorter prefixes. [Checked clients](../CslibFrontierTests/QuantifiedSAT.lean), [#5450](https://github.com/cslib-community/cslib-frontier/issues/5450). |
| 5.11, bounded alternation characterization | Lemma | 96 / 112 | **Partial.** [PH.lean](../CslibFrontier/Computability/Complexity/Classes/PH.lean) defines the bounded-quantifier levels, and [Alternation.lean](../CslibFrontier/Computability/Complexity/Classes/Alternation.lean) defines native `ATIME`. No general bridge equating each fixed level with polynomial-time ATMs having that bounded number of alternations was located. [#4086](https://github.com/cslib-community/cslib-frontier/issues/4086) owns parametric alternating-resource simulations, not explicitly this level-by-level characterization. |
| 5.12, AP = PSPACE | Theorem | 96 / 112 | **Source issue; corrected endpoint covered.** Under Definition 4.1 the draft's $\mathrm{PSPACE}$ contains a problem in $\mathrm{EXPSPACE}\setminus\mathrm{PSPACE}$, which is not in $\mathrm{AP}$, the native $\mathrm{PSPACE}$ ([checked client](../CslibFrontierTests/HeadCounterSimulation.lean), [collapse](#ever-nonblank-space-collapses)); $\mathrm{AP}$ (Definition 5.10) involves no space bound. Corrected (visited-cell) endpoint: `AP_eq_PSPACE` in [Savitch.lean](../CslibFrontier/Computability/Complexity/Classes/Alternation/Savitch.lean), together with `mem_AP_iff_exists_mem_ATIME` in [Alternation.lean](../CslibFrontier/Computability/Complexity/Classes/Alternation.lean). This is native polynomial-time alternation with least-fixed-point acceptance and finite-state binary machines. The class equality asserts no resource-exact simulation for each time bound; [#4086](https://github.com/cslib-community/cslib-frontier/issues/4086) retains the quantitative simulations. The PSPACE side uses visited-cell space. |
| 5.13, $SAT\notin TISP(n^{1.1},n^{0.1})$ | Theorem | 96 / 112 | **Partial.** [TimeSpace/Basic.lean](../CslibFrontier/Computability/Complexity/Classes/TimeSpace/Basic.lean) defines simultaneous bounds on one machine; the speedup and slowdown below are implemented. No inspected theorem proves this SAT endpoint. [#2896](https://github.com/cslib-community/cslib-frontier/issues/2896) owns the nondeterministic-linear-time lower-bound program but explicitly excludes transfer to SAT; [#4225](https://github.com/cslib-community/cslib-frontier/issues/4225) owns the small-formula Cook–Levin milestone and records the later local-computability/generation work needed for that transfer. Polynomial-time SAT completeness cannot preserve these exponents. The library `TISP` space component counts visited cells, whereas the draft's TISP bounds the "cells of its read/write tapes" that the machine uses; if these are its ever-nonblank cells, a visited-cell lower bound needs a further comparison preserving both bounds. The time bound caps head travel, so the [collapse](#ever-nonblank-space-collapses) does not apply. |
| 5.14.1, $TISP(n^{12},n^2)\subseteq\Sigma_2TIME(n^8)$ | Lemma | 97 / 113 | **Partial (space measure).** `TISP_pow_twelve_subset_SigmaTwoTIME` in [Speedup.lean](../CslibFrontier/Computability/Complexity/Classes/TimeSpace/Speedup.lean) proves exactly these integer exponents using $(n+1)$ powers to handle length zero. The target is `SigmaTwoTIME`'s explicit verifier semantics, not a proved identification with all two-alternation ATMs (5.11). The source `TISP` class in the library uses visited-cell space; the draft's TISP (printed p. 96 / PDF p. 112) bounds the cells the machine "uses". Read as visited cells, this is the draft's class. Read as ever-nonblank cells, the time bound $n^{12}$ caps head travel, so the [collapse](#ever-nonblank-space-collapses) does not apply, but a configuration then needs $O(n^2\log n)$ bits, not $O(n^2)$, and the printed exponents are not established by its proof; no simulation preserving both bounds was identified. |
| 5.14.2, slowdown from $NTIME(n)\subseteq DTIME(n^{1.2})$ | Lemma | 97 / 113 | **Partial (fractional resource endpoint).** `SigmaTwoTIME_subset_NTIME` in [Slowdown.lean](../CslibFrontier/Computability/Complexity/Classes/TimeSpace/Slowdown.lean) proves the general clock/majorization version; `SigmaTwoTIME_succ_pow_subset_NTIME_succ_pow` gives integer-power instances. The displayed $n^{9.6}$ conclusion needs a natural-valued fractional-power clock and its constructibility/bounds; no checked specialization to this literal exponent was located. The same quantitative program is tracked by [#2896](https://github.com/cslib-community/cslib-frontier/issues/2896). |
| 5.15, $\Sigma_i^p=NP^{\Sigma_{i-1}SAT}$ | Theorem | 98 / 114 | **Covered.** `SigmaP_succ_eq_NPWithOracle_SigmaSAT` in [QuantifiedSAT/Oracle.lean](../CslibFrontier/Computability/Complexity/Problems/QuantifiedSAT/Oracle.lean) proves the equality for every positive preceding level and every instance encoding. The oracle is the total raw-word language `encQBF '' SigmaSAT k`, rejecting malformed words. `SigmaP_succ_eq_iUnion_NPWithOracle` in [PH/Oracle.lean](../CslibFrontier/Computability/Complexity/Classes/PH/Oracle.lean) gives the union-over-oracles form. Guess the verifier witness and transcript; yes answers are certified in Σₖ and no answers in Πₖ. [Checked clients](../CslibFrontierTests/PHOracle.lean), [#5451](https://github.com/cslib-community/cslib-frontier/issues/5451). |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 5.1, Definition 5.1 (the class Σ₂^p) | Definition | 92 / 108 | **Covered.** `Cslib.Complexity.SigmaP` at level `2` in [PH.lean](../CslibFrontier/Computability/Complexity/Classes/PH.lean). |
| 5.4, Definition 5.4 (Polynomial Hierarchy) | Definition | 93 / 109 | **Covered.** `Cslib.Complexity.SigmaP`, `Cslib.Complexity.PiP`, and `Cslib.Complexity.PH` in [PH.lean](../CslibFrontier/Computability/Complexity/Classes/PH.lean). |
| 5.10, Definition 5.10 (alternating Turing machines and ATIME/AP) | Definition | 95 / 111 | **Covered.** `Turing.MultiTapeATM` in [Alternating.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Alternating.lean) and `Cslib.Complexity.ATIME`, `Cslib.Complexity.AP`, and `Cslib.Complexity.ASPACE` in [Classes/Alternation.lean](../CslibFrontier/Computability/Complexity/Classes/Alternation.lean). |


### What the existing API establishes

- Machine-based `AP = PSPACE` is present for visited-cell PSPACE. It does not substitute for the fixed-alternation
  machine/quantifier equivalences; the oracle characterization is covered by row 5.15.
- The visited-cell TISP speedup has the advertised integer exponents. The general slowdown states the costs needed
  to instantiate fractional bounds, but existence of a general theorem is not a checked instance.
- The SAT time–space endpoint remains open even after the intermediate alternation-trading
  lemmas: both the quantitative lower bound and the sufficiently efficient SAT reduction matter.
## Chapter 6: circuits

Snapshot: `b91d5151fd7dc665a5e3efcb466077caf44e690d` on 2026-11-12, with CSLib pin
`ee99dd30bd1a9f466c25a51b39a5cb0bfe4d2342`. The twelve numbered results were checked in
PDF pages 117–130, including the continuation of 6.26. Searches inspected Boolean circuits,
advice, circuit-value/satisfiability, PH and EXP modules on that snapshot, and the pinned CSLib
circuit API. Negative searches below mean that no matching endpoint was located in these
sources, not that no equivalent general theorem can exist. Open and closed issue/PR searches
included uniform circuits, PRAM, DC uniformity, Meyer and circuit hierarchies.

The library uses straight-line De Morgan circuits with free input wires and gate-count size,
including constant gates; the draft counts all vertices, including inputs. Polynomial classes
survive this change, but explicit size bounds require translation. Machine classes use native
multitape machines and explicit embeddings `enc : α ↪ List Bool`; choose `encBits` for the
draft's bit-string languages. Statements over arbitrary encodings only require correctness on
the encoding image, without an implicit efficient validity test.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 6.7, uniform circuits characterize P | Theorem | 104 / 120 | **Partial.** `Cslib.Complexity.CircuitValue.computableInLogSpace_tableauInstance` and `exists_uniformCircuits` in [CircuitValue/Completeness.lean](../CslibFrontier/Computability/Complexity/Problems/CircuitValue/Completeness.lean) give the logspace tableau writer and a polynomial-time unary-length circuit constructor; [CircuitValue.lean](../CslibFrontier/Computability/Complexity/Problems/CircuitValue.lean)'s `CircuitValue.mem_P` supplies evaluation. The public family theorem certifies polynomial-time generation, not a bundled logspace-uniform-family equivalence. Uniform-family APIs and the remaining uniform simulations are tracked by [#4224, B2–B4](https://github.com/cslib-community/cslib-frontier/issues/4224). |
| 6.11, polynomial advice | Theorem | 106 / 122 | **Covered.** `Cslib.Circuits.Boolean.PPoly_eq_PAdvice` in [Advice.lean](../CslibFrontier/Computability/Circuit/Boolean/Advice.lean) equates circuits with polynomial-length, length-dependent advice and a polynomial-time decider. `PAdvice` uses framed advice/input pairs and polynomially bounded functions, rather than literally taking the union of the exact bounds $n^c/n^d$. This is the polynomial-class endpoint, with finite lengths absorbed in constants. |
| 6.13, Karp–Lipton | Theorem | 106 / 122 | **Covered.** `Cslib.Complexity.PH_eq_SigmaP_two_of_SAT` and `PH_eq_SigmaP_two_of_NP_subset_PPoly` in [PH/KarpLipton.lean](../CslibFrontier/Computability/Complexity/Classes/PH/KarpLipton.lean). The latter quantifies over all encoded instance types; the former only needs SAT under `encCNF`. `NP_subset_PPolyOn_iff_SAT` connects the ordinary bit-string premise to the SAT premise. The collapse is the quantified-verifier PH, for every explicit encoding. |
| 6.14, Meyer EXP collapse | Theorem | 107 / 123 | **Endpoint not located.** The conclusion is $\mathrm{EXP}=\Sigma_2^p$ under $\mathrm{EXP}\subseteq\mathrm{P/poly}$; ordinary Karp–Lipton only collapses PH. Searches of EXP/PH, circuit and Meyer-named modules found no EXP-to-second-level simulation. [Sparse/Meyer.lean](../CslibFrontier/Computability/Complexity/Classes/Sparse/Meyer.lean) concerns sparse/tally oracle characterizations of P/poly. [#891](https://github.com/cslib-community/cslib-frontier/issues/891) owns Kabanets–Impagliazzo, not this standalone endpoint; [#889](https://github.com/cslib-community/cslib-frontier/issues/889) has related easy-witness objectives, without this acceptance criterion. |
| 6.15, almost-all circuit lower bound | Theorem | 107 / 123 | **Covered, in a stronger form.** [`Cslib.Circuits.Boolean.card_computableFunctions_two_pow_div_five_mul_le`](../CslibFrontier/Computability/Circuit/Boolean/CountingBound.lean): for $n\ge16$, at most $2^{2^n/4}$ of the $2^{2^n}$ functions on $n$ inputs have a De Morgan circuit with at most $2^n/(5n)$ gates. A draft circuit with fewer than $2^n/(10n)$ vertices (inputs included, no constant gates) has fewer than $2^n/(5n)$ gates, so this covers the draft's $n\ge100$, $2^n/(10n)$ statement; [CircuitSizeHierarchy.lean](../CslibFrontierTests/CircuitSizeHierarchy.lean) checks that translation. The draft's proof step $s^{3s}\le2^{2^n/10}$ at $s=2^n/(10n)$ is false (at $n=100$, $3s\log_2 s\approx0.27\cdot2^n$), but any bound $2^{c2^n}$ with $c<1$ proves the theorem. |
| 6.17, size hierarchy | Theorem | 108 / 124 | **Covered.** [`Cslib.Circuits.Boolean.SIZE_sub_ssubset_of_isLittleO`](../CslibFrontier/Computability/Circuit/Boolean/Hierarchy.lean) assumes $n<T(n)<T'(n)$ for every $n$, $T'(n)<2^n/(100n)$ eventually and $T\log T=o(T')$, and concludes `SIZE (T - n) ⊂ SIZE (T' - n)`. It reduces to `SIZE_ssubset`. Qualifications: the cap $2^n/(100n)>T'(n)$ is read eventually, as is standard for asymptotic hypotheses; the literal every-$n$ reading cannot hold for $n\le14$ and would make the theorem vacuous. Sizes are the draft's vertex count minus the $n$ inputs, under the gate-count convention of `SIZE` (constant gates allowed, no separate output vertex). [CircuitSizeHierarchy.lean](../CslibFrontierTests/CircuitSizeHierarchy.lean) checks the hypotheses at $T=n+1$, $T'=(n+1)^3+1$. |
| 6.24, parallel computation and NC | Theorem | 110 / 126 | **Endpoint not located.** No PRAM/interconnection-network machine simulation in either direction was located. [DepthClasses.lean](../CslibFrontier/Computability/Circuit/Boolean/DepthClasses.lean)'s `Cslib.Circuits.Boolean.NC` and `AC` are nonuniform circuit classes, whereas the draft uses logspace-uniform families. The draft also leaves network routing/load details informal; processor operations, word width, communication cost and uniform setup must be fixed before claiming an equivalence. [#4224](https://github.com/cslib-community/cslib-frontier/issues/4224) owns uniform-circuit work, not a parallel-machine model. |
| 6.26, consequences of P-completeness | Theorem | 110–111 / 126–127 | **Partial.** `Cslib.Complexity.LogSpaceReducible.mem_L` in [LogSpace.lean](../CslibFrontier/Computability/Complexity/Classes/LogSpace.lean), with `L_subset_P`, gives the general L half by the definition of P-hardness. `CircuitValue.mem_L_iff_forall_P_eq_L` in [CircuitValue/Completeness.lean](../CslibFrontier/Computability/Complexity/Problems/CircuitValue/Completeness.lean) explicitly records that instance. The NC half requires uniform NC and closure under logspace reductions, not membership in the existing nonuniform `NC i`; see [#4224](https://github.com/cslib-community/cslib-frontier/issues/4224). |
| 6.27, CIRCUIT-EVAL is P-complete | Theorem | 111 / 127 | **Covered.** `Cslib.Complexity.CircuitValue.logSpaceComplete` in [CircuitValue/Completeness.lean](../CslibFrontier/Computability/Complexity/Problems/CircuitValue/Completeness.lean), under native logspace many-one reductions. `encCircuitValue` explicitly encodes arity, circuit code and assignment; these are typed valid circuit instances, not a claim about rejecting every malformed binary string. |
| 6.29, DC-uniform exponential circuits | Theorem | 111 / 127 | **Endpoint not located.** No direct-connection-uniform exponential-size constant-depth characterization of PH, nor its unrestricted-depth EXP extension, was located in circuit/PH/EXP source searches. Existing `AC 0` has polynomial size and no uniformity condition. The target needs polynomial-time local gate/edge access with binary gate indices and a precise encoding of the input length. The related descriptive-complexity plan [#4075](https://github.com/cslib-community/cslib-frontier/issues/4075) is not itself this circuit endpoint. |
| 6.31, CKT-SAT hardness | Lemma | 112 / 128 | **Covered.** `Cslib.Complexity.CircuitSAT_npHard` in [CircuitSAT.lean](../CslibFrontier/Computability/Complexity/Problems/CircuitSAT.lean). The proof reduces encoded CNF SAT to typed De Morgan circuits and invokes native Cook–Levin. It proves the endpoint, rather than the draft's alternative direct machine-to-circuit presentation. |
| 6.32, CKT-SAT reduces to 3SAT | Lemma | 112 / 128 | **Covered by the general reduction API; not separately named.** `Cslib.Complexity.ThreeSAT_npHard` in [ThreeSAT.lean](../CslibFrontier/Computability/Complexity/Problems/ThreeSAT.lean) applies to `CircuitSAT.mem_NP` in [CircuitSAT.lean](../CslibFrontier/Computability/Complexity/Problems/CircuitSAT.lean), giving precisely the native polynomial-time many-one reduction from `encCircuit 1` to `encCNF`. This is not a claim that the chapter's particular local Tseitin construction is the chosen proof. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 6.1, Definition 6.1 (Boolean circuits) | Definition | 102 / 118 | **Covered.** `Cslib.Circuits.Circuit` (pinned CSLib) instantiated on `Cslib.Circuits.Boolean.DeMorganBasis` in [DeMorgan.lean](../CslibFrontier/Computability/Circuit/Boolean/DeMorgan.lean) formalizes straight-line Boolean circuits (counting gates rather than all vertices including inputs). |
| 6.2, Definition 6.2 (circuit families and SIZE) | Definition | 103 / 119 | **Covered.** `Cslib.Circuits.Boolean.SIZE` in [PPoly.lean](../CslibFrontier/Computability/Circuit/Boolean/PPoly.lean). |
| 6.3, Definition 6.3 (P/poly) | Definition | 103 / 119 | **Covered.** `Cslib.Circuits.Boolean.PPoly` and `Cslib.Circuits.Boolean.PPolyOn` in [PPoly.lean](../CslibFrontier/Computability/Circuit/Boolean/PPoly.lean). |
| 6.5, Definition 6.5 (logspace-uniform circuit families) | Definition | 104 / 120 | **Covered.** `Cslib.Circuits.Circuit.IsLogspaceUniform` in [UniformDepth.lean](../CslibFrontier/Computability/Circuit/Boolean/UniformDepth.lean) formalizes logspace-uniform circuit families via logspace circuit-description generation. |
| 6.9, Definition 6.9 (Turing machines with advice) | Definition | 105 / 121 | **Partial.** `Cslib.Complexity.PWithAdvice` in [Advice.lean](../CslibFrontier/Computability/Complexity/Classes/Advice.lean) defines `P/a(n)` with exact-length advice strings; general `DTIME(T)/a(n)` is not separately parameterized. |
| 6.18, Definition 6.18 (efficient parallel algorithms) | Definition | 109 / 125 | **Not reusable.** Informal motivating prose referring to an unspecified "parallel computer" with $n^{O(1)}$ processors and $\log^{O(1)} n$ time; immediately replaced by the formal circuit class `NC` in Definition 6.21. |
| 6.21, Definition 6.21 (Nick's class or NC) | Definition | 109 / 125 | **Covered.** `Cslib.Circuits.Boolean.LogspaceUniformNC` in [UniformDepth.lean](../CslibFrontier/Computability/Circuit/Boolean/UniformDepth.lean) defines logspace-uniform `NC^i`, and `Cslib.Circuits.Boolean.NC` in [DepthClasses.lean](../CslibFrontier/Computability/Circuit/Boolean/DepthClasses.lean) defines nonuniform `NC^i`. |
| 6.22, Definition 6.22 (AC) | Definition | 109 / 125 | **Covered.** `Cslib.Circuits.Boolean.LogspaceUniformAC` in [UniformDepth.lean](../CslibFrontier/Computability/Circuit/Boolean/UniformDepth.lean) defines logspace-uniform `AC^i`, and `Cslib.Circuits.Boolean.AC` in [DepthClasses.lean](../CslibFrontier/Computability/Circuit/Boolean/DepthClasses.lean) defines nonuniform `AC^i`. |
| 6.25, Definition 6.25 (P-completeness) | Definition | 110 / 126 | **Covered.** `Cslib.Complexity.LogSpaceReducible` in [Classes/LogSpace.lean](../CslibFrontier/Computability/Complexity/Classes/LogSpace.lean) and logspace-completeness (`CircuitValue.logSpaceComplete` in [CircuitValue/Completeness.lean](../CslibFrontier/Computability/Complexity/Problems/CircuitValue/Completeness.lean)). |
| 6.28, Definition 6.28 (DC-Uniform) | Definition | 111 / 127 | **Not located.** Direct-connection-uniform (`SIZE`/`TYPE`/`EDGE`) exponential-size circuit families are not defined (see row 6.29). |
| 6.30, Definition 6.30 (CKT-SAT) | Definition | 112 / 128 | **Covered.** `Cslib.Complexity.CircuitSAT` in [CircuitSAT.lean](../CslibFrontier/Computability/Complexity/Problems/CircuitSAT.lean). |


### What the existing circuit API establishes

- The advice equivalence and Karp–Lipton collapse are actual class results, with explicit
  encodings, rather than assumptions bundled into circuit records.
- The tableau writer is certified in logarithmic space; the exported `exists_uniformCircuits`
  theorem exposes polynomial-time generation. A new uniform-family interface should reuse that
  writer, not repeat the machine simulation. The unresolved uniform NC questions remain in #4224.
- Counting and interpolation of circuit complexity give the 6.15 density bound and the 6.17
  hierarchy under the draft's hypotheses, with the vertex count translated to gates.

## Chapter 7: randomized computation

Snapshot: `b91d5151fd7dc665a5e3efcb466077caf44e690d` on 2026-11-12, with the same CSLib pin as
Chapter 6. All 21 numbered results were checked in PDF pages 131–162, including the random-walk
and expander appendices. A PDF text-heading scan across both chapters found no additional
numbered result headings beyond these 33; remarks, examples, definitions and exercise requests
are not counted. The PDF itself was inspected for the formulas in 7.5, 7.11, 7.12,
7.35–7.36 and 7.41. Searches covered randomized classes, probabilistic computation, concentration,
coins and expander modules, pinned CSLib, and targeted pinned Mathlib searches for coin extraction
and expander Chernoff results. Negative findings retain those search limits. No new Lean client
or build was run for this documentation audit. Chapters 6–7 total 26 Covered (including six corrected source statements), 4 Partial,
3 Endpoint not located, 0 other Source issue and 0 Unverified results. The six corrected
rows retain their source-error notes. Rows 7.14 and 7.15 were
updated after the snapshot by [#5144](https://github.com/cslib-community/cslib-frontier/issues/5144),
rows 7.28, 7.30 and 7.41 by [#5942](https://github.com/cslib-community/cslib-frontier/issues/5942), rows 6.15 and 6.17 by
[#6072](https://github.com/cslib-community/cslib-frontier/issues/6072), and row 7.8 by
[#6107](https://github.com/cslib-community/cslib-frontier/issues/6107).

Unless otherwise qualified, complexity declarations below are in `Cslib.Complexity`.
`BPP` and `RP` use native deterministic polynomial-time verifiers on framed instance/random-word
pairs, counting uniformly chosen words of polynomial length; BPP has success at least $2/3$
and RP at least $1/2$. [Time.lean](../CslibFrontier/Computability/Complexity/Classes/Time.lean)'s
`mem_BPP_iff_exists_mem_BPTIME` supplies the fair-coin PTM characterization. `RL`/`BPL` instead
use native fair-coin multitape machines directly, consuming a fresh bit each step, with all-branch
logarithmic workspace and halting. The graph API uses finite undirected regular multigraphs
represented by involutive rotation maps; `spectralExpansion` is the absolute nonconstant
operator norm, and a uniformly chosen starting vertex plus uniform port sequence is the walk
probability space. Simple graphs are a specialization; parallel edges/loops carry multiplicity.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 7.5, Schwartz–Zippel | Lemma | 119 / 135 | **Covered (corrected statement); source issue.** The displayed statement omits $p\ne0$ (and sampling requires nonempty $S$). Take $p=0$, $d=0$ and nonempty $S$: it would assert nonzero evaluation with probability at least one. The corrected result is `MvPolynomial.schwartz_zippel_totalDegree_fintype` in [SchwartzZippel.lean](../CslibFrontier/Foundations/Data/MvPolynomial/SchwartzZippel.lean), over an integral domain with explicit nonzero hypothesis and finite-set counting probability. It specializes to integer coefficients and independent samples with replacement. |
| 7.8, ZPP = RP ∩ coRP | Theorem | 121 / 137 | **Covered.** `iUnion_ZTIME_pow_eq_RP_inter_coRP` in [LasVegas.lean](../CslibFrontier/Computability/Complexity/Classes/Time/LasVegas.lean) states the theorem for the draft's ZPP = ⋃_c ZTIME(n^c) (Definition 7.7, same page): `Cslib.Complexity.ZTIME` with `Turing.MultiTapePTM.DecidesWithZeroErrorInExpectedTime` in [ZeroError.lean](../CslibFrontier/Computability/Complexity/Classes/Time/ZeroError.lean), over native fair-coin machines with expected running time `Turing.MultiTapePTM.expectedTime` (tail sum of the probability of still running) in [ExpectedTime.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/ExpectedTime.lean). `ZTIME_pow_subset_ZPP` (Markov truncation) and `exists_mem_ZTIME_pow_of_mem_ZPP` (a Las Vegas `iterateWhile` that repeats the library's zero-error verifier on fresh coins; expected time bounded by a geometric series in `Turing.MultiTapePTM.tsum_toOuterMeasure_compl_iterateWhile_le`) give `iUnion_ZTIME_pow_eq_ZPP`, which with `ZPP_eq_RP_inter_coRP` in [ZPP.lean](../CslibFrontier/Computability/Complexity/Classes/ZPP.lean) is the theorem ([#6107](https://github.com/cslib-community/cslib-frontier/issues/6107)). Accepting means halting with output `[true]`, and halting without accepting means halting with `[false]`, the library's decider convention. |
| 7.9, inverse-polynomial BPP gap | Lemma | 121 / 137 | **Source issue; corrected endpoint covered.** Requiring success $\ge1/2+\vert x\vert ^{-c}$ on every string is impossible whenever $\vert x\vert ^c<2$ (at $\vert x\vert =1$ the bound is $3/2$) and undefined at length zero, so the literal class misses every problem with such instances. Corrected: `Cslib.Complexity.setOf_exists_BPPWithError_rpow_eq_BPP` in [RelaxedError.lean](../CslibFrontier/Computability/Complexity/Classes/RelaxedError.lean) proves, for real $c>0$ and every encoding, that the problems with a polynomial-time verifier of success $\ge1/2+n^{-c}$ on all instances of length $n\ge N$, for some $N$, are exactly `BPP` (shorter instances are decided by table lookup). The scaled all-lengths form $1/2+(n+1)^{-c}$ does not repair the source: over `encBits` it still needs success $3/2$ on the empty string, so its class is empty (checked in `CslibFrontierTests/RelaxedError.lean`); such all-length bounds are instances of the general `BPPWithError_subset_BPP` (gap $1/q(n)$ from some length on). [#5448](https://github.com/cslib-community/cslib-frontier/issues/5448). |
| 7.10, error reduction | Theorem | 122 / 138 | **Covered, with the 7.9 correction.** `Cslib.Complexity.setOf_exists_BPPWithError_rpow_subset_two_rpow` in [RelaxedError.lean](../CslibFrontier/Computability/Complexity/Classes/RelaxedError.lean): for real $c>0$ and every real $d$, success $\ge1/2+n^{-c}$ from some length on gives a polynomial-time verifier with error $\le2^{-(n+1)^d}$ on every instance (the draft's $2^{-\vert x\vert ^d}$ is trivial at length zero). The majority of $2q(n)^2$ runs (`boundedErrorAt_repeatMajority_sq`, exponential-moment bound `Cslib.five_mul_card_filter_card_filter_le_sq_le` in place of the draft's Chernoff Corollary 7.11) reaches error $1/5$, then `mem_BPP_iff_forall_decidesWithErrorExponent` gives the exponent. |
| 7.11, two-sided Chernoff corollary | Theorem | 122 / 138 | **Covered (corrected statement); source issue.** The PDF prints a two-sided probability strictly below $e^{-\delta^2pk/4}$ without a prefactor. For $k=1$, $p=1/2$, $\delta=1/4$, the left side is one and the right side is less than one. `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul` in [Chernoff.lean](../CslibFrontier/Probability/Chernoff.lean) has the correct two-sided prefactor $2$ for relative deviation; `Cslib.ProbComp.countTrue_average_deviation` in [Concentration.lean](../CslibFrontier/Languages/Probabilistic/Concentration.lean) gives the additive Hoeffding form. These do not establish the false printed formula. |
| 7.12, RP error reduction | Theorem | 122 / 138 | **Covered, with the length-zero convention.** `Cslib.Complexity.RPWithSuccess_succ_rpow_subset_one_sub_two_rpow` in [RelaxedError.lean](../CslibFrontier/Computability/Complexity/Classes/RelaxedError.lean): for real $c,d$ and every encoding, one-sided success $\ge(n+1)^{-c}$ with zero acceptance of nonmembers gives a polynomial-time verifier with success $\ge1-2^{-(n+1)^d}$ and still zero acceptance of nonmembers. The draft writes $n$ for $n+1$, undefined at $n=0$. Proof: $q(n)$ repetitions (`two_pow_le_two_mul_acceptCount_repeatAny`, via $(1-1/q)^q\le1/2$), then `mem_RP_iff_forall_decidesWithOneSidedErrorExponent`. |
| 7.14, fair coins simulate computable bias | Lemma | 124 / 140 | **Partial: exact DDG-tree sampler, expected two fair flips and analytic weighted-series step covered; no PTM runtime (not registered in `CslibFrontierResults/`).** The native coin-flip model is an unbounded coin-reading tree (`Cslib.Probability.DDGTree`); `OracleComp` programs are finite and only express truncated loops. For any binary expansion $d$ of $\rho\in[0,1]$ (stated as a `HasSum`; $\rho=1$ uses $0.111\cdots$), `Cslib.Probability.DDGTree.coinOfDigits_generates` and `expectedFlips_coinOfDigits` in [DDGTree/Digits.lean](../CslibFrontier/Probability/DDGTree/Digits.lean) give exact output law `PMF.coin ρ` and exactly $2$ expected fair bits. For any caller-supplied weight $w$, `expectedCostWith_coinOfDigits` and `expectedCostWith_coinOfDigits_lt_top` evaluate $\sum_n w(n)2^{-n}$ and show finiteness for polynomially bounded $w$; this is an analytic series bound, not a Turing-machine step count. Remaining: compile the digit machine and comparison loop into a single fair-coin `Turing.MultiTapePTM` with exact output law `PMF.coin ρ` and finite `Turing.MultiTapePTM.expectedTime` (charging all real PTM steps), tracked in [#9192](https://github.com/cslib-community/cslib-frontier/issues/9192) (superseding the closed DDG-tree milestone [#5144](https://github.com/cslib-community/cslib-frontier/issues/5144)). |
| 7.15, von Neumann extraction | Lemma | 124 / 140 | **Covered in the coin-reading model.** `Cslib.Probability.DDGTree.vonNeumann` in [DDGTree/Biased.lean](../CslibFrontier/Probability/DDGTree/Biased.lean) is the repeat-until-different tree, run on independent flips of `PMF.coin ρ` (`runWith`). For $0<\rho<1$, `vonNeumann_generatesWith_coin` gives an exactly fair output and `expectedFlipsWith_coin_vonNeumann` exactly $1/(\rho(1-\rho))$ expected flips. The hypothesis is necessary: `exists_generatesWith_coin_iff` shows some tree outputs a fair bit exactly when $0<\rho<1$, since a coin of bias $0$ or $1$ is deterministic. Cost counts coin flips; each flip needs constant work, but no biased-coin machine model exists, so no Turing-machine step count is stated. |
| 7.16, expander-walk error reduction | Theorem | 126 / 142 | **Covered, with the spectral constant explicit.** `Cslib.RotationMap.dens_filter_forall_walkAt_mem_le_pow` in [Hitting.lean](../CslibFrontier/Foundations/Combinatorics/Expander/Hitting.lean) gives $(\beta+\lambda(1-\beta))^k$ for $k\ge1$ uniformly started vertices, stronger than the asymptotic claim. A family requires a fixed $\lambda<1$; the decay constant depends on that bound as well as $\beta$, rather than on $\beta$ alone across arbitrary expander families. |
| 7.17, Adleman | Theorem | 126 / 142 | **Covered.** `Cslib.Circuits.Boolean.BPP_subset_PPolyOn` in [PolynomialTime.lean](../CslibFrontier/Computability/Circuit/Boolean/PolynomialTime.lean), specialized to `encBits`, is BPP ⊆ P/poly. Its general statement is agreement with a circuit language on the encoding image; circuits count gates. |
| 7.18, Sipser–Gács | Theorem | 127 / 143 | **Covered.** `BPP_subset_SigmaP_two_inter_PiP_two` in [PH/SipserLautemann.lean](../CslibFrontier/Computability/Complexity/Classes/PH/SipserLautemann.lean) proves the full two-sided inclusion, for the native seeded-verifier BPP and bounded-quantifier PH with any explicit encoding. |
| 7.22, UPATH ∈ RL | Theorem | 130 / 146 | **Covered as a class endpoint, via a stronger algorithm.** `USTCON_mem_L` in [LogSpace/USTCON.lean](../CslibFrontier/Computability/Complexity/Classes/LogSpace/USTCON.lean), followed by `L_subset_RL` in [LogSpace/Randomized.lean](../CslibFrontier/Computability/Complexity/Classes/LogSpace/Randomized.lean), proves membership for simple undirected graphs encoded by adjacency matrices with named endpoints. This uses Reingold, not the chapter's $n^3$-step random walk or hitting-time analysis; [#459](https://github.com/cslib-community/cslib-frontier/issues/459) retains that classical randomized-algorithm objective. The chapter's hitting-time analysis for regular multigraphs (Exercise 9(d): $E_{u,v}\le100kn^2$ and the $1000n^3$-step miss bound) is `hittingTime_randomWalk_le_hundred_mul` and `ten_mul_card_filter_walkAt_ne_le` in [MarkovChain/RotationMap](../CslibFrontier/Probability/MarkovChain/RotationMap.lean); the log-space algorithm built on it is not formalized. |
| 7.27, spectral mixing of a distribution | Lemma | 137 / 153 | **Covered by a general analytic bound; probability-vector corollary not separately named.** `Cslib.RotationMap.expect_walk_pow_sub_expect_sq_le` in [Mixing.lean](../CslibFrontier/Foundations/Combinatorics/Expander/Mixing.lean) contracts variance by $\lambda^{2T}$. For a probability vector $p$, multiply its mean-square inequality by $n$ and use $\sum p_i^2\le1$ to recover $|A^Tp-\mathbf1/n|_2\le\lambda^T$. The library uses uniform averages rather than unnormalized Euclidean sums. |
| 7.28, connected looped graph gap | Lemma | 137 / 153 | **Covered.** `Cslib.RotationMap.spectralExpansion_le_one_sub_of_preconnected_of_loop` in [Connected.lean](../CslibFrontier/Foundations/Combinatorics/Expander/Connected.lean) states the draft's $\lambda(G)\le1-1/(8dn^3)$ for a connected $d$-regular multigraph on $n$ vertices with a self-loop at every vertex, with the absolute spectral expansion. The proof is the draft's edge-by-edge argument, without Cheeger's inequality; it gives the sharper $\lambda(G)^2\le1-1/(dn^3)$ (`spectralExpansion_sq_le_one_sub_of_preconnected_of_loop`). The half-loop Cheeger bound `spectralExpansion_le_of_preconnected` remains as a separate result with a different hypothesis. |
| 7.30, pointwise mixing | Theorem | 138 / 154 | **Covered.** `Cslib.RotationMap.card_pow_lt_two_mul_card_mul_card_filter_neighbor_pow_eq` in [Connected.lean](../CslibFrontier/Foundations/Combinatorics/Expander/Connected.lean): for every $d$-regular multigraph on $n$ vertices with a self-loop at every vertex (not necessarily connected), every $j$ reachable from $s$ and every $T\ge10dn^3\ln n$, $d^T<2n\cdot\#\{k\in D^T: \text{the walk from } s \text{ along } k \text{ ends at } j\}$, i.e. $\Pr[X_T=j]>1/(2n)$ for uniform port sequences. The natural logarithm and the non-strict bound make the hypothesis weaker than the draft's $T>10dn^3\log n$ for any base $\le e$. The proof restricts to the component of $s$ (`componentGraph`) and uses pointwise mixing (`abs_walk_pow_ite_eq_sub_le`) with the squared 7.28 bound; the draft's route through $\lambda\le1-1/(8dn^3)$ only gives $\lambda^T<n^{-5/4}$, too weak at $n=3$ with the natural logarithm. |
| 7.35, existence of expanders | Theorem | 141 / 157 | **Covered (corrected statement); source issue.** With Definition 7.34's normalization $\vert E(S,\bar S)\vert \ge\rho d\vert S\vert $, the claimed $\rho=1-\epsilon$ for every $\epsilon>0$ is impossible for positive degree and sufficiently large even $n$: averaging over half-size sets gives some cut ratio at most $n/(2(n-1))$. Loops only decrease it. `Cslib.RotationMap.exists_forall_exists_spectralExpansion_le` in [Existence.lean](../CslibFrontier/Foundations/Combinatorics/Expander/Existence.lean) supplies a fixed positive-degree constant-gap multigraph family. `Cslib.RotationMap.le_edgeExpansion_expander` gives unnormalized edge expansion at least $1/6000$ for the 120-regular family, hence normalized expansion at least $1/720000$ on nontrivial vertex types. This covers constant positive expansion, not the false near-one normalized bound. |
| 7.36, combinatorial versus spectral expansion | Theorem | 141 / 157 | **Covered (part 2 corrected); source issue in part 2.** `Cslib.RotationMap.le_edgeExpansion_of_spectralExpansion_le` in [Cheeger.lean](../CslibFrontier/Foundations/Combinatorics/Expander/Cheeger.lean) gives part 1 after dividing edge expansion by degree. `secondEigenvalue_le_one_sub_edgeExpansion_sq_div` gives the correct one-sided Cheeger bound. The draft uses the absolute spectral parameter: the two-vertex single-edge graph has $\rho=1$ but absolute nonconstant eigenvalue $1$, contradicting its claimed $\le1-\rho^2/2$. A second-largest-eigenvalue or suitable laziness convention is required. |
| 7.37, expander mixing lemma | Lemma | 141 / 157 | **Covered.** `Cslib.RotationMap.abs_card_interedges_sub_le_mul_sqrt` in [Mixing.lean](../CslibFrontier/Foundations/Combinatorics/Expander/Mixing.lean) states the displayed bound exactly, counting directed ports from $S$ to $T$ with multiplicity and using normalized absolute spectral expansion. |
| 7.38, expander walks stay in a set | Theorem | 143 / 159 | **Covered by a stronger bound.** `Cslib.RotationMap.dens_filter_forall_walkAt_mem_le` in [Hitting.lean](../CslibFrontier/Foundations/Combinatorics/Expander/Hitting.lean) gives $\beta(\beta+\lambda(1-\beta))^{k-1}$ for $k\ge1$, even for varying bad sets. Since $\beta\le\sqrt\beta$ for $0\le\beta\le1$, this implies the draft's $((1-\lambda)\sqrt\beta+\lambda)^{k-1}$. Uniform start and port sampling match the draft's walk distribution. |
| 7.40, adjacency decomposition | Lemma | 144 / 160 | **Partial; auxiliary lemma not separately formalized.** The orthogonal mean/mean-zero split and spectral contraction used by the draft are present in `Cslib.RotationMap.expect_walk_pow_sub_expect_sq_le` and its proof in [Mixing.lean](../CslibFrontier/Foundations/Combinatorics/Expander/Mixing.lean). No inspected public statement exposes $A=(1-\lambda)J+\lambda C$ with $|C|\le1$. The case $\lambda=0$ needs its own branch rather than the draft proof's division by $\lambda$. The stronger 7.38 proof does not require this named matrix decomposition. |
| 7.41, expander Chernoff | Theorem | 145 / 161 | **Covered (corrected statement); source issue.** The PDF prints $2e^{+(1-\lambda)\delta^2k/60}$, which is at least $2$, so it gives no concentration; the intended bound has a negative exponent. `Cslib.RotationMap.dens_filter_abs_visitCount_div_sub_gt_lt` in [Expander/Chernoff.lean](../CslibFrontier/Foundations/Combinatorics/Expander/Chernoff.lean) proves the draft's statement with that sign corrected: for spectral expansion at most $\lambda$, a set $B$ of density $\beta$, the $k=t+1$ vertices of a uniformly started $t$-step walk and every $\delta>0$, $\Pr[\vert\sum_i B_i/k-\beta\vert>\delta]<2e^{-(1-\lambda)\delta^2k/60}$, strictly as printed. `dens_filter_abs_visitCount_div_sub_dens_gt_le` gives the sharper constant $36$ ($\le$), and `dens_filter_le_abs_sum_walkAt_le` the same bound for any $g$ with mean zero and $\vert g\vert\le1$. The draft omits the proof; this one bounds the moment-generating function through `weightedWalk` (`expect_exp_mul_sum_walkAt_le`). |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 7.1, Definition 7.1 (the classes BPTIME and BPP) | Definition | 116 / 132 | **Covered.** `Cslib.Complexity.BPTIME` in [Time.lean](../CslibFrontier/Computability/Complexity/Classes/Time.lean) and `Cslib.Complexity.BPP` in [BPP.lean](../CslibFrontier/Computability/Complexity/Classes/BPP.lean). |
| 7.4, Definition 7.4 (BPP, alternative seeded-verifier definition) | Definition | 117 / 133 | **Covered.** `Cslib.Complexity.DecidesWithBoundedError` and `Cslib.Complexity.BPP` in [BPP.lean](../CslibFrontier/Computability/Complexity/Classes/BPP.lean) adopt the polynomial-length uniform-random-tape verifier formulation directly. |
| 7.6, Definition 7.6 (RTIME, RP and coRP) | Definition | 120 / 136 | **Covered.** `Cslib.Complexity.DecidesWithOneSidedError`, `Cslib.Complexity.RP`, and `Cslib.Complexity.coRP` in [RP.lean](../CslibFrontier/Computability/Complexity/Classes/RP.lean). |
| 7.7, Definition 7.7 (ZTIME and ZPP) | Definition | 121 / 137 | **Covered.** `Turing.MultiTapePTM.DecidesWithZeroErrorInExpectedTime` and `Cslib.Complexity.ZTIME` in [Time/ZeroError.lean](../CslibFrontier/Computability/Complexity/Classes/Time/ZeroError.lean), together with `Cslib.Complexity.ZPP` in [ZPP.lean](../CslibFrontier/Computability/Complexity/Classes/ZPP.lean). |
| 7.19, Definition 7.19 (randomized polynomial-time reduction) | Definition | 129 / 145 | **Covered.** `Cslib.Complexity.BPReducible` in [BPP/RandomizedReduction.lean](../CslibFrontier/Computability/Complexity/Classes/BPP/RandomizedReduction.lean) formalizes bounded-error randomized reductions. |
| 7.20, Definition 7.20 (BP · NP) | Definition | 129 / 145 | **Covered.** `Cslib.Complexity.BPOp` in [Operators.lean](../CslibFrontier/Computability/Complexity/Classes/Operators.lean) defines the `BP·` operator and `BPReducible` in [BPP/RandomizedReduction.lean](../CslibFrontier/Computability/Complexity/Classes/BPP/RandomizedReduction.lean) formalizes randomized reductions to `ThreeSAT`. |
| 7.21, Definition 7.21 (the classes BPL and RL) | Definition | 130 / 146 | **Covered (visited-cell space).** `Turing.MultiTapePTM.RunsInLogSpace`, `Cslib.Complexity.RL`, and `Cslib.Complexity.BPL` in [LogSpace/Randomized.lean](../CslibFrontier/Computability/Complexity/Classes/LogSpace/Randomized.lean). |
| 7.25, Definition 7.25 (the spectral parameter λ(G)) | Definition | 135 / 151 | **Covered.** `Cslib.RotationMap.spectralExpansion` in [Expander/Basic.lean](../CslibFrontier/Foundations/Combinatorics/Expander/Basic.lean) defines the second-largest normalized eigenvalue parameter on regular multigraphs. |
| 7.31, Definition 7.31 ((n, d, λ)-graphs) | Definition | 139 / 155 | **Covered.** `Cslib.RotationMap` with `Cslib.RotationMap.spectralExpansion` bound in [Expander/Basic.lean](../CslibFrontier/Foundations/Combinatorics/Expander/Basic.lean). |
| 7.34, Definition 7.34 (combinatorial edge expansion) | Definition | 141 / 157 | **Covered.** `Cslib.RotationMap.edgeExpansion` in [Expander/Cheeger.lean](../CslibFrontier/Foundations/Combinatorics/Expander/Cheeger.lean). |
| 7.39, Definition 7.39 (Euclidean matrix operator norm) | Definition | 144 / 160 | **Covered.** Standard Euclidean operator norm on real matrices (`ContinuousLinearMap.opNorm` via Mathlib; used in [Expander/Basic.lean](../CslibFrontier/Foundations/Combinatorics/Expander/Basic.lean)). |


### What the existing randomized API establishes

- Adleman and Sipser–Gács–Lautemann are native class inclusions. The weak-gap normalization
  is a separate missing bridge; constant-error amplification alone must not be counted as 7.9.
- The zero-error equality is proved for bounded-time partial answers. Relating it to expected-time
  Las Vegas machines, and certifying the two biased-coin procedures, needs runtime semantics beyond
  the distributional identity of a Bernoulli PMF.
- The expander API gives spectral mixing, one-sided Cheeger, and a stronger all-bad-walk bound
  than 7.38. It distinguishes the second eigenvalue from its absolute analogue. An expander
  occupation-time Chernoff bound remains distinct from all these endpoints.

The source issues above are checks of the literal draft, not refutations of the standard corrected
results. In particular, 7.9/7.10 need a feasible gap for all required lengths (proved with the gap
required from some length on),
7.35 needs a corrected normalization/constant, and 7.36 needs the correct
spectral convention. Definition 7.39 also says “maximum” where the operator norm requires the
least valid upper bound; all norm comparisons here use the standard operator norm. Proposed
machine-checked counterexample clients for the elementary source defects are follow-ups, not
artifacts produced or tested by this audit.

The native operator milestone `BPOp_NP` in [ArthurMerlin/Operators.lean](../CslibFrontier/Computability/Complexity/Classes/ArthurMerlin/Operators.lean) proves `BP·NP = AM` and derives the NP advice inclusion for arbitrary instance encodings. Definitions 7.19–7.20 (printed 129 / PDF 145, rendered) use two-sided membership preservation with probability at least 2/3 and define BP·NP through randomized reductions to 3SAT. That correspondence is `Cslib.Complexity.setOf_bpReducible_ThreeSAT` in [ArthurMerlin/RandomizedReduction.lean](../CslibFrontier/Computability/Complexity/Classes/ArthurMerlin/RandomizedReduction.lean), with Definition 7.19 as `Cslib.Complexity.BPReducible` (a uniform strict PPT program) in [BPP/RandomizedReduction.lean](../CslibFrontier/Computability/Complexity/Classes/BPP/RandomizedReduction.lean). It discharges Exercise 8 §5 (printed 166 / PDF 182, rendered; AM[2] = BP·NP, `AMk_two_eq_setOf_bpReducible_ThreeSAT`) and Exercise 7 §6's source collapse (`PH_eq_SigmaP_three_of_bpReducible_compl_ThreeSAT`). Exercise 7 §5's nondeterministic-circuit endpoint remains open.

## Chapter 8: interactive proofs

Snapshot: `b91d5151fd7dc665a5e3efcb466077caf44e690d` on 2026-11-12, CSLib pin
`ee99dd30bd1a9f466c25a51b39a5cb0bfe4d2342`. The 17 numbered results were checked against
PDF pages 163–186, including Claim 8.13.1 and the permanent appendix. PDF text/layout inspection
found no additional numbered theorem, lemma, corollary, claim, fact or proposition headings.
Definitions, remarks and examples are not counted. Searches inspected `Classes/IP`,
`Classes/ArthurMerlin`, `Classes/MIP`, `Computability/PCP`, arithmetic permanent modules and
neighboring source, and searched pinned CSLib. Negative findings mean that no endpoint was
located in these searches, not a proof of absence from all equivalent general theorems.
The native verifier model uses multitape TMs, explicit embeddings `enc : α ↪ List Bool`,
and strict polynomial clocks. `IP` permits stateful word provers with completeness $2/3$ and
soundness $1/3$; those conventions must be distinguished from particular perfectly complete
textbook protocols. Class names below are in `Cslib.Complexity` unless qualified.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 8.3, $\mathrm{dIP}=\mathrm{NP}$ | Theorem | 148 / 164 | **Covered, with a corrected definition.** `Cslib.Complexity.dIP_eq_NP` in [Deterministic](../CslibFrontier/Computability/Complexity/Classes/IP/Deterministic.lean) proves native equality for every explicit instance encoding. `Cslib.Complexity.dIP` is the coin-free case of the `IP` model, not a parallel notion. Its verifier is a `WordQueryComp` program run against every randomized stateful prover, with the same strict oracle-PPT certificate (one machine, one polynomial clock), completeness $1$ and soundness $0$. The clock bounds the verifier's time; `exists_queryBounds_of_mem_dIP` bounds the number and length of messages, so the number of rounds is polynomial. `NP_subset_dIP` reuses the one-message `npVerifier`. `dIP_subset_NP` is the coin-free case of Goldreich 9.2 (`IsInteractiveProof.mem_NP`). Its certificate is a transcript of at most $t$ messages and replies of at most $t$ bits, with the $t$ coins of the realizing machine, where $t$ is the clock, checked by the polynomial-time replay `Interaction.accepts`. Source issue: the draft's Definition 8.2 soundness clause reads $x\notin L\Rightarrow\forall P\ \mathrm{out}_V\langle V,P\rangle(x)=1$, a typo for $=0$; the corrected clause is used. Provers may be randomized; for a coin-free verifier this neither helps completeness nor weakens soundness. Issue [#5146](https://github.com/cslib-community/cslib-frontier/issues/5146). |
| 8.8, Goldwasser–Sipser | Theorem | 152 / 168 | **Covered.** [`IPPolyRounds_subset_AMPolyRounds`](../CslibFrontier/Computability/Complexity/Classes/IP/Games/PolyRounds.lean) proves dynamic $\mathrm{IP}[k(n)]\subseteq\mathrm{AM}[k(n)+2]$. Shape/coin maps are uniformly polynomial-time from unary input length. [`IPPolyQueryBounded_eq_IPPolyRounds`, `IPPolyQueryBounded_subset_AMPolyRounds`](../CslibFrontier/Computability/Complexity/Classes/IP/Games/Oracle.lean) connect strict oracle-PPT verifiers: $q(n)$ request/response exchanges correspond to $2q(n)$ individual moves, followed by two extra moves. The draft's AM[2] convention counts individual messages. The variable-round proof is landed [#4424](https://github.com/cslib-community/cslib-frontier/pull/4424), completing [#3425](https://github.com/cslib-community/cslib-frontier/issues/3425); the older constant-round `IPk_subset_AMk` alone would not suffice. |
| 8.9, GNI in constant-round AM | Theorem | 152 / 168 | **Covered.** [`GraphNonIsomorphism.mem_AM`](../CslibFrontier/Computability/Complexity/Classes/ArthurMerlin/GraphNonIsomorphism.lean), together with [`AMk_two`](../CslibFrontier/Computability/Complexity/Classes/ArthurMerlin/Games.lean), gives two-move membership. Uses the library's finite graph-pair encoding `encGraphIsomorphism`, with bounded error; it does not claim perfect completeness for the displayed draft protocol. |
| 8.11, efficient pairwise independent hashing | Theorem | 153 / 169 | **Partial.** [`Cslib.Probability.isPairwiseIndependentHash_affineHash`](../CslibFrontier/Probability/PairwiseIndependentHash/Affine.lean) proves pairwise independence for affine vector maps over finite fields. This includes scalar maps over a field of size $2^n$ mathematically, but does not itself construct a uniform polynomial-time field presentation of $\mathrm{GF}(2^n)$ for the draft's scalar family. Binary affine matrices used by the AM API are an alternative family. |
| Claim 8.13.1, set-hashing lower bound | Lemma | 155 / 171 | **Covered.** [`Cslib.Probability.IsPairwiseIndependentHash.three_quarters_mul_le_dens_filter_mem_image`](../CslibFrontier/Probability/PairwiseIndependentHash.lean) proves the $\frac34|S|/|Y|$ bound under $2|S|\le |Y|$, for every fixed target $y$. Averaging over independent uniform $y$ gives the draft version; no efficiency claim is part of this finite probability lemma. |
| 8.16, GI completeness collapses level two | Theorem | 157 / 173 | **Covered.** [`SigmaP_two_eq_PiP_two_of_npComplete_GraphIsomorphism`](../CslibFrontier/Computability/Complexity/Classes/ArthurMerlin/Collapse.lean) states the draft's $\Sigma_2=\Pi_2$ for `NPComplete encGraphIsomorphism GraphIsomorphism`, at every instance encoding. It shares the step `coNP_subset_AM_of_npComplete_GraphIsomorphism` with the stronger `PH_eq_SigmaP_two_of_npComplete_GraphIsomorphism`. Checked client: [ArthurMerlin.lean](../CslibFrontierTests/ArthurMerlin.lean). |
| 8.17, LFKN–Shamir | Theorem | 157 / 173 | **Covered.** [`IP_eq_PSPACE`](../CslibFrontier/Computability/Complexity/Classes/IP/Shamir.lean), using `PSPACE_subset_IP` and [`IP_subset_PSPACE`](../CslibFrontier/Computability/Complexity/Classes/IP/PSPACE.lean), proves equality for every explicit input encoding. Native strict oracle-PPT verifiers and polynomial workspace replace the draft's informal machine bounds; the lower direction is through encoded TQBF arithmetization. |
| 8.18, $\#\mathrm{SAT}_D\in\mathrm{IP}$ | Theorem | 158 / 174 | **Covered, with a wider language.** [`SharpSATExact_mem_IP`](../CslibFrontier/Computability/Complexity/Classes/IP/Shamir.lean) puts `SharpSATExact` (the pairs $(\varphi,K)$ with exactly $K$ satisfying assignments, [CountingSAT.lean](../CslibFrontier/Computability/Complexity/Problems/CountingSAT.lean)) in `IP encSharpSATTarget`, through `C=P` ⊆ `PP` ⊆ `PSPACE` = `IP`. The draft restricts $\varphi$ to 3CNF formulas of $n$ variables. The library language takes any CNF and counts assignments to its occurring variables. On 3CNF instances that use all $n$ variables the two agree. The proof is not the draft's sumcheck protocol. Checked client: [QBFProtocol.lean](../CslibFrontierTests/QBFProtocol.lean). |
| 8.20, PSPACE circuits imply PSPACE = MA | Theorem | 162 / 178 | **Covered (visited-cell space; bit-string languages).** 2026-11-29 update (`979cf21b13`, #9091): `Cslib.Complexity.EasyWitness.PSPACE_subset_MA_of_PSPACE_subset_PPoly` in [EasyWitness/PSPACEinMA.lean](../CslibFrontier/Computability/Complexity/Classes/EasyWitness/PSPACEinMA.lean) proves `PSPACE encBits ⊆ MA encBits` whenever every bit-string language in `PSPACE encBits` lies in `Cslib.Circuits.Boolean.PPoly` ([PPoly.lean](../CslibFrontier/Computability/Circuit/Boolean/PPoly.lean)), building on `Cslib.Complexity.exists_bestReply_of_isInteractiveProof` ([IP/BestReply.lean](../CslibFrontier/Computability/Complexity/Classes/IP/BestReply.lean)) and `Cslib.Complexity.EasyWitness.exists_adviceEval_of_PSPACE_subset_PPoly` ([EasyWitness/AdviceEval.lean](../CslibFrontier/Computability/Complexity/Classes/EasyWitness/AdviceEval.lean)). Together with `Cslib.Complexity.MA_subset_PiP_two` ([ArthurMerlin/PH.lean](../CslibFrontier/Computability/Complexity/Classes/ArthurMerlin/PH.lean)) and `Cslib.Complexity.PH_subset_PSPACE` ([Inclusions.lean](../CslibFrontier/Computability/Complexity/Classes/Inclusions.lean)), this establishes `PSPACE = MA` on bit-string languages under visited-cell space. |
| 8.23, GNI program checker | Theorem | 163 / 179 | **Endpoint not located.** The private/public-coin GNI protocols do not establish a checker for an arbitrary supplied program: global correctness must give acceptance always, while error at the designated instance must be detected with probability at least $1-2^{-k}$, in polynomial oracle time. No checker contract/endpoint was located. |
| 8.24, GI, permanent and TQBF have checkers | Theorem | 163 / 179 | **Endpoint not located.** No oracle-checker construction for these three problems was located. The required honest-prover implementation with access to the problem is additional to protocol soundness. [#892](https://github.com/cslib-community/cslib-frontier/issues/892) concerns delegation/MIP, not this checker endpoint. |
| 8.25, NC checkers for P-complete languages | Theorem | 164 / 180 | **Endpoint not located.** No NC oracle-checker endpoint or transfer along NC reductions was located. The oracle/query convention and uniformity of NC must be fixed; membership of the language in P does not supply this parallel checker. |
| 8.26, BFL, NEXP = MIP | Theorem | 164 / 180 | **Covered.** The draft assumes two noncommunicating provers. [`MIP₂_eq_NEXP`](../CslibFrontier/Computability/Complexity/Classes/MIP.lean) gives this equality for every input encoding and a strict polynomial-time verifier with completeness 2/3 and soundness 1/3. The same module proves the equality for each language admitting a protocol with a constant number of provers. |
| 8.27, NEXP = PCP[poly, poly] | Theorem | 164 / 180 | **Covered in the static bit-oracle model.** [`NEXP_subset_PCPPoly`](../CslibFrontier/Computability/Complexity/Classes/MIP/PCP.lean) constructs one fixed proof per yes-instance for a strict polynomial-time verifier. Its polynomial running time bounds the random bits, query count and address length. The reverse follows by [`PCPPoly_subset_MIP₂`](../CslibFrontier/Computability/Complexity/Classes/MIP/Oracularization.lean) and [`MIP₂_subset_NEXP`](../CslibFrontier/Computability/Complexity/Classes/MIP/NEXP.lean). |
| 8.28, PCP theorem | Theorem | 165 / 181 | **Covered.** [`NP_eq_PCP_log`](../CslibFrontier/Computability/PCP/Completeness.lean) proves equality with `PCP (fun n => Nat.log 2 n + 1) (fun _ => 1) input`. [`PCP`](../CslibFrontier/Computability/Complexity/Classes/PCP.lean) includes constant multipliers in both bounds, so this is logarithmic randomness and constantly many nonadaptive Boolean queries, with perfect completeness and soundness $1/2$, not literally one query. Input length is the explicit encoding length. |
| 8.30, Lipton permanent random self-reduction | Theorem | 168 / 184 | **Partial (query-complexity model; source arithmetic boundary at $n \in \{1, 2\}$).** [`liptonPermanentTrial`, `liptonPermanentTrial_prob_ge`, `liptonPermanentTrial_prob_ge_of_three_mul_lt`, `liptonPermanentPlurality`, `liptonPermanentPlurality_prob_toReal_ge`, `liptonPermanentPlurality_prob_toReal_ge_of_three_mul_lt`, `liptonPermanentPlurality_prob_toReal_ge_of_four_mul`, `liptonPermanentPlurality_prob_toReal_ge_of_three_mul_succ`](../CslibFrontier/Computability/Complexity/Problems/Permanent/Lipton.lean), built on [`Matrix.permanentLinePoly`](../CslibFrontier/Foundations/Data/Matrix/Permanent/Line.lean), the vector-space generalization of [`Cslib.Code.lagrangeDecode` and `Cslib.Code.nonzeroNodes`](../CslibFrontier/Foundations/Data/Code/SelfCorrection.lean), [`Oracle/Vector.lean`](../CslibFrontier/Languages/Probabilistic/Oracle/Vector.lean), and [`Probabilistic/Plurality.lean`](../CslibFrontier/Languages/Probabilistic/Plurality.lean) ([#5458](https://github.com/cslib-community/cslib-frontier/issues/5458)): over any finite field $F$ with $n + 2 \le |F|$ (implied by the draft's $|F| > 3n$ for $n \ge 1$, `add_two_le_card_of_three_mul_lt`) and $n + 1$ distinct nonzero evaluation points $\nu : \mathrm{Fin}(n+1) \hookrightarrow F$ (`Cslib.Code.nonzeroNodes`), `liptonPermanentTrial ν A` draws a uniform $R \in F^{n \times n}$, makes $n + 1$ queries $O(A + \nu_i R)$ (`isQueryBounded_liptonPermanentTrial`, `length_transcript_liptonPermanentTrial`), and Lagrange-interpolates at $0$. Under the draft's error bound $\#\{M \mid O(M) \ne \mathrm{perm}(M)\} \le |F|^{n^2}/(3n)$, a single trial outputs $\mathrm{perm}(A)$ with probability $\ge 1 - (n+1)/(3n)$ (`liptonPermanentTrial_prob_ge`, `liptonPermanentTrial_prob_toReal_ge`, `liptonPermanentTrial_prob_ge_of_three_mul_lt`, `liptonPermanentTrial_prob_toReal_ge_of_three_mul_lt`). **Source arithmetic boundary for $k$-trial plurality amplification:** under denominator $3n$, the single-trial failure bound $(n+1)/(3n)$ equals $2/3$ at $n = 1$ and $1/2$ at $n = 2$, and is strictly below $1/2$ ($\le 4/9 = 1/2 - 1/18$) for $n \ge 3$. Accordingly, `liptonPermanentPlurality_prob_toReal_ge` (and `liptonPermanentPlurality_prob_toReal_ge_of_three_mul_lt`) proves success probability $\ge 1 - 2^{-k/162}$ for $n \ge 3$ under denominator $3n$, `liptonPermanentPlurality_prob_toReal_ge_of_four_mul` proves $\ge 1 - 2^{-k/32}$ for $n \ge 2$ under denominator $4n$, and `liptonPermanentPlurality_prob_toReal_ge_of_three_mul_succ` proves $\ge 1 - 2^{-k/18}$ for all $n$ under denominator $3(n+1)$ (all specialized from `liptonPermanentPlurality_prob_toReal_ge_of_margin`), using $k(n+1)$ queries (`isQueryBounded_liptonPermanentPlurality`). Field arithmetic and uniform matrix sampling are modeled in `ProbOracleComp` and not charged as bit-level TM runtime. [Checked clients](../CslibFrontierTests/LiptonPermanent.lean). |
| Claim 8.32, permanent interactive proof | Lemma | 169 / 185; proof continues 170 / 186 | **Endpoint not located.** No certified protocol for a claimed permanent value with the appendix's recursive minor interpolation, perfect completeness and accumulated soundness bound was located. IP = PSPACE gives a route to abstract membership after an encoded language/space proof, but does not verify this particular protocol. Neither [#321](https://github.com/cslib-community/cslib-frontier/issues/321) nor [#892](https://github.com/cslib-community/cslib-frontier/issues/892) explicitly owns it. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 8.1, Definition 8.1 (interaction of deterministic functions) | Definition | 148 / 164 | **Covered.** `Cslib.Complexity.Prover`, `Cslib.Complexity.Prover.run` in [IP.lean](../CslibFrontier/Computability/Complexity/Classes/IP.lean) and deterministic interaction in [IP/Deterministic.lean](../CslibFrontier/Computability/Complexity/Classes/IP/Deterministic.lean). |
| 8.2, Definition 8.2 (deterministic proof systems dIP) | Definition | 148 / 164 | **Covered (corrected verifier/prover model).** `Cslib.Complexity.dIP` in [IP/Deterministic.lean](../CslibFrontier/Computability/Complexity/Classes/IP/Deterministic.lean) (see row 8.3). |
| 8.5, Definition 8.5 (IP and IP[k]) | Definition | 149 / 165 | **Covered.** `Cslib.Complexity.IsInteractiveProof` and `Cslib.Complexity.IP` in [IP.lean](../CslibFrontier/Computability/Complexity/Classes/IP.lean), and `Cslib.Complexity.IPk` / `Cslib.Complexity.IPPolyRounds` in [IP/Games.lean](../CslibFrontier/Computability/Complexity/Classes/IP/Games.lean) and [IP/Games/PolyRounds.lean](../CslibFrontier/Computability/Complexity/Classes/IP/Games/PolyRounds.lean). |
| 8.7, Definition 8.7 (AM, AM[k] and MA) | Definition | 151 / 167 | **Covered.** `Cslib.Complexity.AM`, `Cslib.Complexity.MA` in [ArthurMerlin.lean](../CslibFrontier/Computability/Complexity/Classes/ArthurMerlin.lean), and `Cslib.Complexity.AMk` in [ArthurMerlin/Games.lean](../CslibFrontier/Computability/Complexity/Classes/ArthurMerlin/Games.lean). |
| 8.10, Definition 8.10 (pairwise independent hash functions) | Definition | 153 / 169 | **Covered.** `Cslib.Probability.IsPairwiseIndependentHash` in [PairwiseIndependentHash.lean](../CslibFrontier/Probability/PairwiseIndependentHash.lean). |
| 8.21, Definition 8.21 (program checker) | Definition | 162 / 178 | **Not located.** No general Blum–Kannan program-checker definition is formalized (see rows 8.23–8.25). |
| 8.29, Definition 8.29 (matrix permanent) | Definition | 167 / 183 | **Covered.** Mathlib `Matrix.permanent` together with encoded permanent problems `Cslib.Complexity.IntPermanent` and `Cslib.Complexity.ZeroOnePermanent` in [Permanent/Basic.lean](../CslibFrontier/Computability/Complexity/Problems/Permanent/Basic.lean). |
| 8.31, Definition 8.31 (interpolated minor matrix D_A(x)) | Definition | 169 / 185 | **Not located.** The appendix's recursive minor-interpolation polynomial matrix `D_A(x)` for the permanent interactive proof is not formalized (see row 8.32). |


### What the existing API establishes

- Dynamic public/private-coin games have a uniform Goldwasser–Sipser conversion. The oracle
  bridge counts a request/response exchange as two moves; constant-round collapse is separate.
- IP = PSPACE and the PCP theorem are actual class equalities. No claim is made here that their
  proof terms implement each auxiliary protocol in the draft.
- Lipton's permanent random self-reduction (`liptonPermanentTrial`, `liptonPermanentPlurality`) is
  certified in the `ProbOracleComp` query model over finite fields, while the reverse MIP direction
  and program-checker endpoints remain distinct. The audit proposes gaps, not ownership
  transfers from the existing implementation issues.

## Chapter 9: counting complexity

Snapshot and native model: the Chapter 8 snapshot above. All nine numbered results were checked
against PDF pages 187–201. Searches covered `Classes/SharpP`, `GapP`, `Toda`, `ValiantVazirani`,
`CookLevin/Counting`, counting problems, permanent and graph-counting source, plus pinned CSLib.
No additional numbered result headings were found in the PDF text/layout scan. Negative findings
have the same qualified scope as Chapter 8. `SharpP enc` counts fixed-polynomial-length accepted
Boolean witnesses of a native polynomial-time verifier; its machine correspondence is
[`mem_SharpP_iff_exists_machine`](../CslibFrontier/Computability/Complexity/Classes/SharpP/Characterization.lean).
Binary result encoding and the reduction type matter: parsimonious completeness and polynomial-time
oracle completeness must not be identified. Names below are in `Cslib.Complexity` unless qualified.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 9.4, $\#\mathrm{CYCLE}\in\mathrm{FP}\Rightarrow\mathrm{P}=\mathrm{NP}$ | Theorem | 173 / 189 | **Covered.** [`P_eq_NP_of_computableInPolyTime_SharpCycle`](../CslibFrontier/Computability/Complexity/Problems/SharpCycle.lean) proves `ComputableInPolyTime SharpCycle encGraph encNat → P enc = NP enc` for every encoding, via `SharpCycle.DirHamCycle_mem_P`. `SharpCycle G` is the number of simple directed cycles: `Cycle ℕ` values that are nonempty, have no repeated vertex, use only declared vertices, and follow arcs of the edge list. Graphs and their digraph reading are those of `DirHamCycle_npComplete`, so a self-loop is a cycle of length one and repeated edges count once. FP is read, as in the draft, as binary output. The gadget reduction `SharpCycle.reduce` is native polynomial-time (`computableInPolyTime_reduce`). The exact criterion `SharpCycle.mem_DirHamCycle_iff` is `G ∈ DirHamCycle ↔ 2^(m·n) ≤ SharpCycle (reduce G)`, with `n` distinct vertices and `m = n² + n + 3` layers. **Source issue in the proof:** with the draft's `m = n log n + 1` levels (base-two logarithm, idealized as an integer), the draft's stated bound does not establish separation at its threshold $n^{n^2}$: its own non-Hamiltonian bound $(2^m)^{n-1}n^{n-1}=2^{n-1}n^{n^2-1}$ exceeds $n^{n^2}$ by the factor $2^{n-1}/n>1$ for $n\ge3$. This refutes the displayed estimate, not separation itself; no graph whose actual count reaches the threshold is claimed. The formal proof compares with $2^{mn}$ and bounds the cycles of `G` by $2^n n!<2^m$. Claimed in [#5145](https://github.com/cslib-community/cslib-frontier/issues/5145). |
| Proposition 9.6, complete counting in FP collapses #P | Theorem | 174 / 190 | **Covered.** [`mem_SharpP_iff_computableInPolyTime_of_bitGraph`](../CslibFrontier/Computability/Complexity/Classes/SharpP/MetricOracle.lean): for a fixed instance encoding `encA`, if every #P function under `encA` is computable in polynomial time relative to the bit graph of `g` (Definition 9.5; at `encA = encBits` this is the draft's word-domain premise, and `SharpPMetricComplete.computableInPolyTimeWithOracle` supplies it at every encoding for #SAT and the 0/1 permanent) and `g` is computable in polynomial time with binary output, then #P and FP agree under `encA`. FP is natural-valued functions with binary output. The draft's functions are on $\{0,1\}^*$; the library allows any instance encoding of `g` with a polynomial-time `Decoder`, which `bitGraph_mem_P` in [Oracle/Counting.lean](../CslibFrontier/Computability/Complexity/Classes/Oracle/Counting.lean) uses to reject non-codes. The hypothesis $g\in\#P$ is not needed. The metric-completeness analogue is `SharpPMetricHard.computableInPolyTime`. Checked clients for #SAT and for the word-domain premise: [SharpPOracleCollapse.lean](../CslibFrontierTests/SharpPOracleCollapse.lean). |
| 9.7, #SAT completeness | Theorem | 174 / 190 | **Covered.** [`Cslib.Complexity.CookLevin.SharpSAT_sharpPComplete`](../CslibFrontier/Computability/Complexity/CookLevin/Counting.lean) proves parsimonious completeness, stronger than oracle hardness. Counts assignments to the distinct variables occurring in encoded CNF, with uniquely determined auxiliary tableau variables. `encCNF` replaces the draft's unspecified Boolean-formula representation. |
| 9.8, Valiant, 0/1 permanent #P-completeness | Theorem | 175 / 191 | **Covered.** `Cslib.Complexity.zeroOnePermanent_sharpPMetricComplete` in [Permanent/Valiant](../CslibFrontier/Computability/Complexity/Problems/Permanent/Valiant.lean): the 0/1 permanent of dense Boolean tables (`encBoolTable`) is in #P (native permutation-matrix verifier, `ZeroOnePermanent.mem_SharpP`) and #P-hard under one-query metric reductions, each map a native polynomial-time machine. Definition 9.5's form, every `g ∈ #P` in `FP^perm` with an oracle answering the permanent's bits, is `zeroOnePermanent_computableInPolyTimeWithOracle` (derived via [MetricOracle](../CslibFrontier/Computability/Complexity/Classes/SharpP/MetricOracle.lean)). Qualification: the proof is Goldreich's (Propositions 6.21/6.22, clause gadget with `c = 12`), not the draft's XOR-gadget proof, whose constant is stated inconsistently (`4^m` and `4^{3m}`); the theorem statement does not depend on it. The draft leaves the XOR gadget's analysis as Exercise 3; that lemma is `Cslib.Complexity.XorGadget.permanent_replace` (exercise row 9 §3). Algebraic VNP-completeness remains [#321](https://github.com/cslib-community/cslib-frontier/issues/321). Delivered under [#5147](https://github.com/cslib-community/cslib-frontier/issues/5147). |
| 9.11, Toda | Theorem | 179 / 195 | **Covered.** [`PH_subset_PWithOracle_bitGraph_SharpSAT`](../CslibFrontier/Computability/Complexity/Classes/Toda/SharpSAT.lean) proves `PH enc ⊆ PWithOracle (bitGraph encCNF SharpSAT) enc` for every encoding: one deterministic polynomial-time oracle program per problem, run against the fixed oracle language of the bits of `#SAT`. As in Definition 9.5 and Exercise 9 §2, access to the function oracle is access to its bit graph, and `encCNF` replaces the draft's unspecified Boolean-formula representation (as in 9.7). The program makes one query: [`SharpPHard.mem_PWithOracle_bitGraph_of_testBit`](../CslibFrontier/Computability/Complexity/Classes/Toda/SharpSAT.lean) maps the bit of a #P value that decides the problem (`exists_SharpP_testBit_of_mem_BPOp_ParityP`) through the parsimonious reduction of `CookLevin.SharpSAT_sharpPHard` to one bit of a #SAT value. The proof is not the draft's: it uses the counting/bit-extraction route of [`PH_subset_PWithSharpPOracle`](../CslibFrontier/Computability/Complexity/Classes/Toda.lean) (see Lemmas 9.18 and 9.19 below), not the draft's formula transformations. Checked clients: [TodaSharpSAT.lean](../CslibFrontierTests/TodaSharpSAT.lean). |
| 9.15, Valiant–Vazirani | Theorem | 180 / 196 | **Partial.** [`ValiantVazirani.three_div_le_dens_reduce_mem_USAT`](../CslibFrontier/Computability/Complexity/Classes/ValiantVazirani/Reduction.lean) gives success at least $3/(32(v+3))$, where $v$ counts variable occurrences, with `reduce_mem_UNSAT` preserving unsatisfiability. The draft requires $1/(8n)$ for $n$ variables and outputs odd-SAT. Unique satisfiability implies odd parity, but the parameter bound is weaker. [`NP_subset_RPWithPromiseOracle_PromiseUSAT`](../CslibFrontier/Computability/Complexity/Classes/ValiantVazirani.lean) gives the amplified promise-oracle consequence. |
| Lemma 9.16, isolation | Lemma | 180 / 196 | **Covered.** [`Cslib.Probability.IsPairwiseIndependentHash.three_sixteenths_le_dens_filter_card_filter_eq_one`](../CslibFrontier/Probability/PairwiseIndependentHash.lean) gives $3/16\ge1/8$ under $|Y|\le4|S|$ and $2|S|\le|Y|$, exactly the source size window written without truncated natural subtraction. It holds for arbitrary finite pairwise independent families and fixed target, including the zero target. |
| Lemma 9.18, constant alternation to random parity | Lemma | 181 / 197 | **Partial.** The two-sided formula-level step is [`Toda.exists_boundedError_ParitySAT_alternation`](../CslibFrontier/Computability/Complexity/Classes/Toda/RandomParitySAT.lean). For `c` blocks and polarity `q` it gives a polynomial-time map `A : PrenexQBF × List Bool → CNF ℕ` and a random-string length `ρ`. For every well-formed prenex formula with `c` blocks (any quantifier-free matrix), `A (a, r) ∈ ParitySAT` holds for at least $2/3$ of `r` when the formula is true and at most $1/3$ when it is false. It composes `PH_subset_BPOp_ParityP` with `ParitySAT_parityPComplete` (`Toda.exists_boundedError_ParitySAT_of_mem_PH`). [`Toda.exists_isRandomParityRep_alternation`](../CslibFrontier/Computability/Complexity/Classes/Toda/Hierarchy.lean) gives the verifier-level representations with inverse-exponential two-sided error. Remaining endpoint: the draft requires **no false positives**, $\Pr[A(\psi)\in\oplus\mathrm{SAT}]=0$ on false $\psi$. **Gap in the printed proof:** after the first step the formula has an initial $\oplus_z$. If exactly two $z$ have nonempty $S_z$, then $\psi$ is false, but a failed isolation for one of them makes the output true. The rewriting $\forall x\,P\Leftrightarrow\neg\exists x\,\neg P$ with identity (4) also reverses the error direction. No counterexample to the printed statement is known, so this is not recorded as a source error. Claimed in [#6108](https://github.com/cslib-community/cslib-frontier/issues/6108). |
| Lemma 9.19, parity to counts modulo $2^{m+1}$ | Lemma | 183 / 199 | **Covered.** [`Toda.exists_formulaAmplification`](../CslibFrontier/Computability/Complexity/Classes/Toda/FormulaAmplification.lean) gives a deterministic polynomial-time map `T : QBF ℕ × ℕ → CNF ℕ` (input `encPair encQBF encUnary`, so $1^m$ is unary). For every quantifier-free $\psi$, which need not be in CNF, as in Definition 9.14, `SharpSAT (T (ψ, m))` is $-1$ in `ZMod (2^(m+1))` when $\psi$ has an odd number of satisfying assignments and $0$ otherwise. `QBF.modelCount` in [SharpFormula](../CslibFrontier/Computability/Complexity/Problems/SharpFormula.lean) counts assignments of the free variables. The source's $\varphi$ is read as the output $T(\psi,1^m)$. Qualification: the proof composes Toda's binomial amplifier (`Toda.cast_card_filter_countingTest`) with parsimonious Cook–Levin; it does not iterate the draft's $4\tau^3+3\tau^4$. **Source issue in the proof:** the draft's sum formula $\varphi+\psi$ on $\max\{n,m\}+1$ variables counts $2^{\max\{n,m\}-n}\#\varphi+2^{\max\{n,m\}-m}\#\psi$ when $n\ne m$, and $4\tau^3+3\tau^4$ adds formulas with $3n$ and $4n$ variables. Padding the shorter summand repairs this; it is not a numbered result. Claimed in [#6108](https://github.com/cslib-community/cslib-frontier/issues/6108). |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 9.2, Definition 9.2 (#P) | Definition | 172 / 188 | **Covered.** `Cslib.Complexity.SharpP` in [SharpP.lean](../CslibFrontier/Computability/Complexity/Classes/SharpP.lean). |
| 9.5, Definition 9.5 (#P-completeness) | Definition | 174 / 190 | **Covered.** `Cslib.Complexity.SharpPComplete` in [SharpP/Completeness.lean](../CslibFrontier/Computability/Complexity/Classes/SharpP/Completeness.lean). |
| 9.10, Definition 9.10 (α-approximation algorithm for counting) | Definition | 178 / 194 | **Covered.** `Cslib.Complexity.ApproxWithin` and `Cslib.Complexity.IsFPRAS` in [FPRAS.lean](../CslibFrontier/Computability/Complexity/Classes/FPRAS.lean). |
| 9.13, Definition 9.13 (⊕P) | Definition | 179 / 195 | **Covered.** `Cslib.Complexity.ParityP` in [ParityP.lean](../CslibFrontier/Computability/Complexity/Classes/ParityP.lean). |
| 9.14, Definition 9.14 (⊕ quantifier and ⊕SAT) | Definition | 180 / 196 | **Covered.** `Cslib.Complexity.ParitySAT` in [CountingSAT.lean](../CslibFrontier/Computability/Complexity/Problems/CountingSAT.lean) (over CNF formulas; general unquantified Boolean formulas are polynomially reducible). |


### What the existing API establishes

- The witness and machine definitions of #P are connected, and #SAT has exact parsimonious
  completeness. Algebraic VNP membership of the permanent is a separate theorem.
- Toda's theorem holds with the fixed #SAT bit oracle, by one query to a parsimonious image of
  the instance. This audit distinguishes that alternative proof machinery from the draft's
  one-sided/formula-level auxiliary lemmas.
- Valiant–Vazirani isolation has a strong finite probability lemma, but the implemented formula
  reduction documents a weaker occurrence-dependent success bound.

## Chapter 10: cryptography

Snapshot: the Chapter 8 snapshot above. All eight numbered results were checked against PDF
pages 203–219; the PDF scan found no additional numbered result heading. The zero-knowledge
application in §10.4 is unnumbered and is discussed below, not counted as an extra theorem.
Inspection covered `Crypto/Computational` (OWF, PRG, Goldreich–Levin, discrete log, stretch,
nonuniform security and ZK), `Crypto/Primitives/PRG`, and BPP derandomization, plus pinned CSLib.
Negative searches are qualified as above. Uniform crypto theorems use word algorithms with
native strict PPT certificates, unary security parameters and negligible advantage. Such an
asymptotic theorem does not establish an explicit finite-time security exponent. All `Crypto`
names below are in `Cslib.Crypto` unless otherwise indicated.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 10.5, discrete-log random self-reduction | Theorem | 191 / 207 | **Partial.** [`PrimeOrderGroupFamily.uniform_smul_generator_add`](../CslibFrontier/Crypto/Computational/DiscreteLog.lean) supplies the uniform group-mask identity in prime-order groups. No recovery/repetition theorem with time $O(\delta^{-1}\log(1/\epsilon)(t(n)+\mathrm{poly}(n)))$ was located. The draft uses the full multiplicative group modulo prime $p$, of order $p-1$, which is generally composite; the prime-order subgroup interface is not that model. The proof text's reciprocal-log repetition count is a typo relative to the theorem's bound. |
| Corollary 10.6, worst-case to almost-all discrete log | Theorem | 191 / 207 | **Partial.** The masking infrastructure above is present, but no asymptotic hardness transfer for every infinite prime sequence was located. “Hard” and “almost all” need explicit time/success and sequence quantifiers; no claim about an unproved discrete-log assumption follows from the group identity alone. |
| 10.12, prediction versus indistinguishability | Theorem | 194 / 210 | **Partial.** [`PRG.Generator.advantage_le_sum_predictionAdvantage`, `PRG.Generator.advantage_predictionTest`](../CslibFrontier/Crypto/Primitives/PRG/NextBit.lean) prove finite hybrid/probability relations. The [uniform next-bit equivalence](../CslibFrontier/Crypto/Computational/PseudorandomGenerator/NextBit.lean) supplies strict-PPT reductions for polynomial-time length-regular stretching generators. The remaining quantitative target is the draft's time budget $2t(n)$ with $t(n)\ge N(n)^2$. Also Definition 10.9 samples the prediction index only up to seed length $n$ although the output length is $N(n)$; the usual full-output next-bit convention must be used before identifying the source theorem with this API. |
| 10.13, OWF iff PRG | Theorem | 196 / 212 | **Covered.** [`exists_oneWay_iff_exists_pseudorandomGenerator`](../CslibFrontier/Crypto/Computational/PRGToOneWay.lean), using [`OneWay.exists_pseudorandomGenerator`](../CslibFrontier/Crypto/Computational/OneWayToPRG.lean), proves the uniform strict-PPT/negligible-advantage equivalence for word functions. One-bit stretch is amplified to arbitrary polynomial stretch by [`PseudorandomGenerator.amplify`](../CslibFrontier/Crypto/Computational/Stretch.lean). This is existential asymptotic security, with no asserted optimal reduction exponent or concrete candidate OWF. |
| 10.14, Goldreich–Levin | Theorem | 197 / 213 | **Partial.** [`GoldreichLevin.negligible_parityPrediction`, `GoldreichLevin.word_prediction_advantage_le`](../CslibFrontier/Crypto/Computational/GoldreichLevin/WordReduction.lean) give a uniform inverter reduction and negligible prediction bias for general OWFs; [`GoldreichLevin.padded_hardCore`](../CslibFrontier/Crypto/Computational/GoldreichLevin/HardCore.lean) packages a hard-core predicate. The source's explicit $S(n)=\min\{s(n),1/\epsilon(n)\}^{1/8}$ runtime/advantage bound for permutations was not located as a certified theorem. |
| Claim 10.15, averaging good inputs | Lemma | 197 / 213 | **Partial.** [`GoldreichLevin.dens_filter_agreement_ge`, `GoldreichLevin.card_filter_agreement_ge`](../CslibFrontier/Crypto/Computational/GoldreichLevin/Nonuniform.lean) prove density at least $\delta/2$ at agreement threshold $1/2+\delta/2$. The draft requires density at least $\delta$ at that threshold. The reverse-averaging argument can yield a sharper bound, but the located declarations state the weaker constant; no new checked strengthening is claimed. |
| 10.16, iterated permutation PRG | Theorem | 199 / 215 | **Source issue.** The displayed generator has seed length $2n$ and output length $n+N+1$. “$N=n^c$ for any constant $c>0$” fails the chapter's strict-stretch requirement when $0<c<1$ for large $n$. After requiring stretch, [`OneWayPermutation.pseudorandomGenerator`](../CslibFrontier/Crypto/Computational/GoldreichLevin/HardCore.lean) and [`PseudorandomGenerator.amplify`](../CslibFrontier/Crypto/Computational/Stretch.lean) supply a PRG by a different construction; they do not certify the displayed orbit string with its exact ordering/count. |
| 10.17, circuit-secure PRGs derandomize BPP | Theorem | 201 / 217 | **Partial.** [`BPP_subset_DTIME_two_pow_rpow_of_polyStretch_circuitSecurePRG`](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization/CircuitPRG.lean) proves the conclusion $\mathrm{BPP}\subseteq\bigcap_{\epsilon>0}\mathrm{DTIME}(2^{\lceil n^\epsilon\rceil})$, for every instance encoding, under a stronger hypothesis: for every $c>1$ a generator satisfying [`CircuitSecurePRG`](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization/CircuitPRG.lean) for De Morgan circuits of size $k^c$ (Definition 10.11 with nonuniform circuit families as the tests: polynomial-time, output length $\ell(k)>k$, advantage eventually $\le k^{-c'}$ for every $c'$) *and* with output length $\ell(k)\ge k^c$ eventually. Generator evaluation is charged in the DTIME bound through [`exists_computableInO_seedDecider`](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization/SeedEnumeration.lean). From a single generator secure against every polynomial size the full conclusion is proved: [`BPP_subset_DTIME_two_pow_rpow_of_nonuniformPRG`](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization/CircuitPRG.lean) (Goldreich 8.13), via the library's stretch amplification `NonuniformPRG.amplify` and the bridge [`NonuniformPRG.circuitSecurePRG`](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization/CircuitPRG.lean). Remaining ([#5452](https://github.com/cslib-community/cslib-frontier/issues/5452)): Theorem 10.17's own hypothesis gives, for each $c$, a generator of stretch only $m(n)>n$ that fools circuits of the *fixed* size $n^c$. `NonuniformPRG.amplify` needs security against every polynomial size, and amplifying a fixed-size-secure generator by the hybrid argument needs security against distinguishers that also evaluate the generator, whose circuits are not bounded by $n^c$. The available fixed-size premise therefore does not justify the amplification. The gap is fixed-size stretch amplification, not a missing derandomization step. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 10.1, Definition 10.1 (one-way function) | Definition | 189 / 205 | **Covered (asymptotic uniform & nonuniform).** `Cslib.Crypto.OneWay` in [OneWay.lean](../CslibFrontier/Crypto/Computational/OneWay.lean) and `Cslib.Crypto.NonuniformOneWay` in [Nonuniform/Basic.lean](../CslibFrontier/Crypto/Computational/Nonuniform/Basic.lean) formalize asymptotic negligible-advantage security; concrete `(ε(n), s(n))` parameterized security is not separately bundled. |
| 10.9, Definition 10.9 (Blum–Micali next-bit unpredictability) | Definition | 193 / 209 | **Covered.** `Cslib.Crypto.NextBitUnpredictable` and `Cslib.Crypto.NextBitUnpredictableRandomIndex` in [PseudorandomGenerator/NextBit.lean](../CslibFrontier/Crypto/Computational/PseudorandomGenerator/NextBit.lean) (asymptotic PPT model). |
| 10.11, Definition 10.11 (Yao pseudorandom generator) | Definition | 193 / 209 | **Covered.** `Cslib.Crypto.PseudorandomGenerator` in [PseudorandomGenerator.lean](../CslibFrontier/Crypto/Computational/PseudorandomGenerator.lean) and `Cslib.Complexity.CircuitSecurePRG` in [CircuitPRG.lean](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization/CircuitPRG.lean). |


### What the existing API establishes

- General OWF-to-PRG and the converse are present. The explicit-security and displayed-construction
  variants above remain separate from that existence equivalence.
- For the unnumbered zero-knowledge application, [`NonuniformOneWay.exists_zkProof_of_mem_NP`](../CslibFrontier/Crypto/Computational/Nonuniform/ZeroKnowledge.lean)
  supplies auxiliary-input ZK with negligible soundness for NP. Its hypothesis is nonuniform OWF
  security; it must not be reported as an unconditional ZK theorem or silently weakened to a
  uniform-only OWF hypothesis. Existing development records are
  [#324](https://github.com/cslib-community/cslib-frontier/issues/324),
  [#2316](https://github.com/cslib-community/cslib-frontier/issues/2316), and
  [#643](https://github.com/cslib-community/cslib-frontier/issues/643).
- Issue/PR searches included open and closed records for deterministic interactive proofs,
  program checkers, permanent/Lipton, cycle counting, PSPACE/MA, discrete logarithm,
  Goldreich–Levin, PCP and derandomization. No dedicated owner was located for the proposed
  gaps other than the existing records explicitly linked above. Broad roadmap and audit issues
  are leads, not evidence that an exact endpoint has been assigned. Pinned CSLib and available
  Mathlib source searches did not identify the named missing computational endpoints; this is
  not a whole-library semantic audit. No Lean elaboration or axiom-dependency audit was run.

## Chapter 11: decision trees

Snapshot: `b91d5151fd7dc665a5e3efcb466077caf44e690d` (2026-11-12), CSLib pin
`ee99dd30bd1a9f466c25a51b39a5cb0bfe4d2342`. All six numbered results were checked in the PDF text/layout on PDF pp. 227–236. Searches covered decision trees, query measures and their clients, including pinned CSLib `Measures.lean`. These are total finite Boolean functions with unit-cost coordinate queries, not time bounds for Turing machines. Negative searches do not establish semantic absence.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 11.4 (connectivity evasiveness) | Theorem | 212 / 228 | **Covered.** `Cslib.BitString.Graph.complexity_connectivity` in [Connectivity](../CslibFrontier/Computability/QueryComplexity/Connectivity.lean) gives exactly $\binom m2$ edge queries for every $m$. This is graph connectivity, without assuming symmetry under all edge-coordinate permutations; the empty-graph conventions are recorded below. |
| 11.11 | Theorem | 214 / 230 | **Covered.** `Cslib.DecisionTree.complexity_le_certificateComplexity_sq` in [Certificate](../CslibFrontier/Computability/DecisionTree/Certificate.lean) gives $D(f)\le C(f)^2$ for all total Boolean functions. |
| 11.17 (Yao, zero-error expected cost) | Theorem | 216 / 232 | **Covered.** `Cslib.QueryComplexity.zeroErrorComplexity_eq_iSup_distributionalExpectedComplexity` in [YaoExpected](../CslibFrontier/Computability/QueryComplexity/YaoExpected.lean) equates worst-input expected zero-error cost with the supremum of distributional expected deterministic cost. Coordinates are finite; costs count executed queries (including repeats), with free local computation. This is distinct from the bounded-error worst-case-depth theorem in [Yao](../CslibFrontier/Computability/QueryComplexity/Yao.lean); setting its error to zero would not supply this result. |
| 11.20 | Lemma | 217 / 233 | **Covered.** `Cslib.QueryComplexity.sensitivity_le_blockSensitivity` and `blockSensitivity_le_certificateComplexity` in pinned [CSLib Measures.lean](https://github.com/leanprover/cslib/blob/ee99dd30bd1a9f466c25a51b39a5cb0bfe4d2342/Cslib/Computability/QueryComplexity/Measures.lean), followed by `Cslib.DecisionTree.certificateComplexity_le_complexity` in [Sensitivity](../CslibFrontier/Computability/DecisionTree/Sensitivity.lean), give $s(f)\le bs(f)\le D(f)$. |
| 11.21 (Nisan) | Theorem | 217 / 233 | **Covered.** `Cslib.QueryComplexity.certificateComplexity_le_sensitivity_mul_blockSensitivity` in [Relations](../CslibFrontier/Computability/QueryComplexity/Relations.lean) gives exactly $C(f)\le s(f)bs(f)$. Its minimal-block argument also avoids the draft sketch’s unjustified assertion about arbitrary sensitive blocks. |
| 11.24 (both parts) | Theorem | 218 / 234 | **Covered.** `Cslib.DecisionTree.degree_le_complexity` in [Degree](../CslibFrontier/Computability/QueryComplexity/Degree.lean) proves part 1. `Cslib.DecisionTree.complexity_le_degree_mul_blockSensitivity` and `complexity_le_two_mul_degree_pow_three` in [Midrijanis](../CslibFrontier/Computability/QueryComplexity/Midrijanis.lean) strengthen part 2: $D\le\deg(f)bs(f)$ and $D\le2\deg(f)^3$. Degree is exact real multilinear degree; constants have degree and query cost zero, so their case is separate from the positive-degree asymptotic comparison. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 11.1, Definition 11.1 (decision tree cost) | Definition | 211 / 227 | **Covered.** `Cslib.DecisionTree` in [DecisionTree/Basic.lean](../CslibFrontier/Computability/DecisionTree/Basic.lean) and `Cslib.DecisionTree.cost` in [DecisionTree/Cost.lean](../CslibFrontier/Computability/DecisionTree/Cost.lean). |
| 11.2, Definition 11.2 (decision tree complexity D(f)) | Definition | 211 / 227 | **Covered.** `Cslib.DecisionTree.complexity` in [DecisionTree/Basic.lean](../CslibFrontier/Computability/DecisionTree/Basic.lean). |
| 11.7, Definition 11.7 (0- and 1-certificates) | Definition | 213 / 229 | **Covered.** `Cslib.QueryComplexity.PartialAssignment` and `Cslib.QueryComplexity.certificateComplexityAt` in pinned CSLib (`Cslib/Computability/QueryComplexity/Measures.lean`). |
| 11.8, Definition 11.8 (certificate complexity C(f)) | Definition | 213 / 229 | **Covered.** `Cslib.QueryComplexity.certificateComplexity` in pinned CSLib (`Cslib/Computability/QueryComplexity/Measures.lean`). |
| 11.13, Definition 11.13 (randomized decision tree complexity R(f)) | Definition | 215 / 231 | **Covered.** `Cslib.RandomizedDecisionTree`, `Cslib.DecisionTree.randomizedCost`, and `Cslib.QueryComplexity.randomizedComplexity` in [QueryComplexity/Randomized.lean](../CslibFrontier/Computability/QueryComplexity/Randomized.lean) (with expected-cost form in [YaoExpected.lean](../CslibFrontier/Computability/QueryComplexity/YaoExpected.lean)). |
| 11.15, Definition 11.15 (distributional complexity d(A, D)) | Definition | 216 / 232 | **Covered.** `Cslib.DecisionTree.weightedCost` in [DecisionTree/Cost.lean](../CslibFrontier/Computability/DecisionTree/Cost.lean) and `Cslib.QueryComplexity.distributionalExpectedComplexity` in [YaoExpected.lean](../CslibFrontier/Computability/QueryComplexity/YaoExpected.lean). |
| 11.16, Definition 11.16 (distributional decision tree complexity Δ(f)) | Definition | 216 / 232 | **Covered.** `Cslib.QueryComplexity.distributionalComplexity` in [Yao.lean](../CslibFrontier/Computability/QueryComplexity/Yao.lean) and `Cslib.QueryComplexity.distributionalExpectedComplexity` in [YaoExpected.lean](../CslibFrontier/Computability/QueryComplexity/YaoExpected.lean). |
| 11.19, Definition 11.19 (sensitivity) | Definition | 217 / 233 | **Covered.** `Cslib.BitString.sensitivity` and `Cslib.QueryComplexity.blockSensitivity` in pinned CSLib (`Cslib/Computability/QueryComplexity/Measures.lean`). |
| 11.22, Definition 11.22 (polynomial representation of Boolean functions) | Definition | 217 / 233 | **Covered.** Multilinear polynomial representation and Fourier/degree APIs in [BooleanAnalysis/Degree.lean](../CslibFrontier/Foundations/BooleanAnalysis/Degree.lean) and [Fourier.lean](../CslibFrontier/Foundations/BooleanAnalysis/Fourier.lean). |



### Exercise 1 after the audited snapshot

Chapter 11 Exercise 1 (printed p. 218 / PDF p. 234) establishes new theory: a Boolean function
depending on all $n$ bits has $s(f)=\Omega(\log n)$.
[RelevantCoordinates](../CslibFrontier/Computability/QueryComplexity/RelevantCoordinates.lean)
proves `Cslib.BitString.card_relevant_le_sensitivity_mul_four_pow` and
`clog_le_three_mul_sensitivity_of_depends_on_all`: at most $s4^s$ coordinates are relevant, hence
$\operatorname{clog}_2 n\le3s(f)$ when all are relevant. The measures are native maximum
sensitivity, and the empty-coordinate convention is explicit. A nonempty-set local-boundary
cardinality lemma and sensitive-incidence double counting give the bound directly.
The [checked clients](../CslibFrontierTests/SensitivityRelevant.lean) include ignored coordinates,
constants, parity, and singleton/proper-subcube boundary instances. This completes this exercise's
endpoint, not the separate adjacent-pair block construction in Exercise 2 or the full
[#4711](https://github.com/cslib-community/cslib-frontier/issues/4711) objective.

### What the existing query API establishes

- Exact finite query-measure inequalities are available without a machine-encoding translation.
- Bounded-error depth minimax and zero-error expected cost are distinct contracts: bounded-error depth alone does not imply the expected-cost minimax. 11.17 is proved by the dedicated expected-cost theorem `zeroErrorComplexity_eq_iSup_distributionalExpectedComplexity`, not by the depth API.

### Connectivity evasiveness after the audited snapshot

This later formalization fills the historical snapshot’s connectivity gap.
Theorem 11.4 (printed 212 / PDF 228 in the source-pinned public draft) is formalized by
`Cslib.BitString.Graph.complexity_connectivity` in
[QueryComplexity/Connectivity](../CslibFrontier/Computability/QueryComplexity/Connectivity.lean):
for every vertex count $m$, the total labelled undirected simple-graph connectivity function has
exact deterministic edge-query complexity $\binom m2$. Repeated queries are allowed. The proof
uses the draft's bridge adversary with existing partial assignments and Mathlib graph paths;
its graph/edge-word representation is the shared encoding extracted from the clique library.

The result includes the conventions that the empty graph is disconnected and the one-vertex
graph is connected; both functions have complexity zero. The
[checked clients](../CslibFrontierTests/ConnectivityEvasiveness.lean) include a connected path and
a triangle with an isolated vertex, each with three edges, so the claim is not a surrogate based
only on edge count. It does not assert a randomized or machine-runtime lower bound. This is one
formalized mathematical endpoint with validation, review and integration tracked in #4984.
The remaining Chapter 11 theory objectives and the broader #4711 objective remain open; the
chapter audit is recorded above, and the later expected-cost Yao endpoint below.

### Expected-cost Yao after the audited snapshot

The later [YaoExpected](../CslibFrontier/Computability/QueryComplexity/YaoExpected.lean)
formalization fills the historical gap for Theorem 11.17.
`Cslib.QueryComplexity.zeroErrorComplexity_eq_iSup_distributionalExpectedComplexity` proves the
numerical equality, and `exists_optimal_expectedCost` supplies an optimal finite-support
randomized algorithm and a hardest finite-support input distribution. Each distribution also
has a deterministic minimizer (`exists_computes_distributionalCost_eq`). Coordinate types need
only be finite; output types may be infinite. Correctness is everywhere, even outside the input
law's support. Cost counts executed queries, including repeats, with free local computation.
The source is the same pinned draft, Definitions 11.13 and 11.15–11.16 and Theorem 11.17,
printed pages 215–216 / PDF pages 231–232. The [checked clients](../CslibFrontierTests/YaoExpected.lean)
include empty coordinates and natural-number outputs. The separate exact majority-three example (11.14/11.18) is addressed below. Neither supplies
expected machine time or book-wide coverage under
[#4711](https://github.com/cslib-community/cslib-frontier/issues/4711).

### Exact majority example after the audited snapshot

[MajorityThree](../CslibFrontier/Computability/QueryComplexity/MajorityThree.lean) proves
`Cslib.QueryComplexity.zeroErrorComplexity_majority_three`, the exact value $8/3$ in
Examples 11.14 and 11.18 (printed pp. 215–216 / PDF pp. 231–232). The algorithm uniformly mixes
the six short-circuit query orders; the hard input law is uniform on the six nonconstant words.
The lower bound covers every correct deterministic tree, including adaptive and repeated
queries, by a partial-assignment potential and structural induction. It does not identify
arbitrary decision trees with fixed query orders. [Checked clients](../CslibFrontierTests/MajorityThree.lean)
exercise exact costs, explicit input masses and a redundant-query tree. These are executed-query
expectations with free local computation; the broader #4711 objective stays open.

## Chapter 12: communication complexity

Snapshot: `b91d5151fd7dc665a5e3efcb466077caf44e690d` (2026-11-12), CSLib pin
`ee99dd30bd1a9f466c25a51b39a5cb0bfe4d2342`. All ten numbered results were checked on PDF pp. 237–249. The inspected two-party and number-on-forehead (NOF) APIs charge bits in deterministic binary protocol trees, with free local computation. Boolean outputs are converted to signs for discrepancy. Arbitrary monochromatic tilings need not be protocol partitions; rows below retain that distinction.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 12.4 (fooling sets) | Lemma | 223 / 239 | **Covered.** `Cslib.Communication.IsFoolingSet.card_le` in [FoolingSet](../CslibFrontier/Computability/Communication/FoolingSet.lean) injects the fooling set into output-labelled leaves; `Protocol.leafCount_le_two_pow_depth` gives $m\le2^C$, hence the logarithmic bound. The stronger `card_lt_two_pow` additionally assumes the function takes another value. |
| 12.7 (tiling bound) | Theorem | 224 / 240 | **Covered.** `Cslib.Communication.Protocol.exists_rectangle_partition` in [Rectangle](../CslibFrontier/Computability/Communication/Rectangle.lean) and `Protocol.leafCount_le_two_pow_depth` in [Protocol](../CslibFrontier/Computability/Communication/Protocol.lean) give a monochromatic partition with at most $2^C$ rectangles. The minimum tiling number $\chi$ is not a separately located definition; its lower bound follows by taking a minimum. |
| 12.8 | Lemma | 224 / 240 | **Covered.** `Cslib.Communication.IsFoolingSet.card_le_tilingNumber` in [FoolingSet](../CslibFrontier/Computability/Communication/FoolingSet.lean) gives $m\le\chi(f)$ for the minimum over arbitrary monochromatic tilings, beyond the protocol-leaf version `IsFoolingSet.card_le`. |
| 12.10 (rank versus tiling) | Theorem | 224 / 240 | **Covered.** `Cslib.Communication.rank_communicationMatrix_le_tilingNumber` in [Rank](../CslibFrontier/Computability/Communication/Rank.lean) bounds the zero/one matrix rank by the minimum arbitrary monochromatic tiling number, over any commutative semiring with the strong rank condition (in particular any field). Its $0/1$ matrix must not be confused with the sign matrix. |
| 12.11 (discrepancy versus tiling) | Lemma | 225 / 241 | **Covered.** `Cslib.Communication.one_div_discrepancy_le_tilingNumber` in [Discrepancy](../CslibFrontier/Computability/Communication/Discrepancy.lean) proves $\chi(f)\ge1/\mathrm{Disc}(f)$ for arbitrary tilings. The draft uses uniform inputs; the API permits arbitrary PMFs on finite inputs. |
| 12.13 (eigenvalue bound) | Lemma | 225 / 241 | **Covered (corrected statement); source issue.** The claim is stated for any matrix using the largest eigenvalue magnitude. The bilinear estimate used in the proof requires the largest singular value (operator norm), or a symmetric/normal-matrix hypothesis. For example the sign matrix with rows $(1,1)$ and $(-1,-1)$ has eigenvalues zero but a nonzero one-entry rectangle sum. `Cslib.Communication.discrepancy_uniformOfFintype_le_l2_opNorm` in [Spectral](../CslibFrontier/Computability/Communication/Discrepancy/Spectral.lean) proves the corrected operator-norm bound on nonempty finite input sets, using `Matrix.abs_sum_sum_le_l2_opNorm` in [EuclideanOpNorm](../CslibFrontier/Foundations/LinearAlgebra/Matrix/EuclideanOpNorm.lean). The sign convention is the negative of the draft's, preserving norms and absolute rectangle sums. |
| 12.16 (four-corner bound) | Lemma | 226 / 242 | **Covered.** `Cslib.Communication.NOF.discrepancy_uniformOfFintype_pow_le` in [Cube](../CslibFrontier/Computability/Communication/NOF/Cube.lean) specializes to two nonempty finite parties and gives $\mathrm{Disc}(f)^4\le E(f)$, the division-free version. Its `pow_expect_mul_prod_le` proves the auxiliary Cauchy–Schwarz argument; the draft’s unnumbered internal Claims 1 and 2 are not separate chapter-numbered results. |
| 12.20 (NOF partition bound) | Lemma | 229 / 245 | **Covered.** `Cslib.Communication.NOF.Protocol.isCylinderIntersection_leaf` in [Discrepancy](../CslibFrontier/Computability/Communication/NOF/Discrepancy.lean), `run_eq_of_leaf_eq` and `leafCount_le_two_pow_depth` in [Leaf](../CslibFrontier/Computability/Communication/NOF/Leaf.lean) give monochromatic cylinder-intersection fibres partitioning the inputs, with at most $2^C$ leaves. The stated conditional lower bound follows for any lower bound $R$ on all such partitions; no named minimum is required. |
| 12.21 (cube bound) | Lemma | 229 / 245 | **Covered.** `Cslib.Communication.NOF.discrepancy_uniformOfFintype_pow_le` in [Cube](../CslibFrontier/Computability/Communication/NOF/Cube.lean) gives $\mathrm{Disc}(f)^{2^k}\le E(f)$ for $k\ge1$, equivalent to the draft’s root inequality. This is NOF, not number-in-hand communication. |
| 12.22 (generalized inner product) | Theorem | 229 / 245 | **Covered.** `Cslib.Communication.NOF.Protocol.two_mul_le_four_pow_mul_of_ecomplexityFun_gip_le` in [GeneralizedInnerProduct](../CslibFrontier/Computability/Communication/NOF/GeneralizedInnerProduct.lean) proves $2n\le4^k C$ for $k\ge1$, stronger than the stated $\Omega(n/8^k)$. The public-coin theorem in the same module also handles error $1/3$ with additive cost two. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 12.3, Definition 12.3 (fooling set) | Definition | 223 / 239 | **Covered.** `Cslib.Communication.IsFoolingSet` in [FoolingSet.lean](../CslibFrontier/Computability/Communication/FoolingSet.lean). |
| 12.6, Definition 12.6 (monochromatic tiling χ(f)) | Definition | 224 / 240 | **Covered.** `Cslib.Communication.tilingNumber` in [Partition.lean](../CslibFrontier/Computability/Communication/Partition.lean). |
| 12.9, Definition 12.9 (rank-one decomposition rank) | Definition | 224 / 240 | **Covered.** Standard matrix rank (`Matrix.rank` in Mathlib, shown equivalent to rank-one decomposition rank; used throughout [Communication/](../CslibFrontier/Computability/Communication/Discrepancy.lean)). |
| 12.15, Definition 12.15 (rectangle correlation norm E(f)) | Definition | 226 / 242 | **Covered.** `Cslib.Communication.discrepancy` in [Discrepancy.lean](../CslibFrontier/Computability/Communication/Discrepancy.lean) and multiparty box-norm / Gowers discrepancy machinery in [Communication/NOF/Discrepancy.lean](../CslibFrontier/Computability/Communication/NOF/Discrepancy.lean) (see rows 12.16 and 12.23). |



### Arbitrary tiling milestones after the audited snapshot

These three later formalizations fill the arbitrary-tiling gaps in the historical snapshot above.
The complete chapter comparison was integrated in
[#4764](https://github.com/cslib-community/cslib-frontier/pull/4764); its snapshot rows are retained.
Source pages: printed 224–225 / PDF 240–241 of the pinned draft. Definition 12.6 minimizes over
arbitrary disjoint monochromatic rectangles, independently of protocol trees.

`RectanglePartition` in [Partition](../CslibFrontier/Computability/Communication/Partition.lean)
models labelled finite tilings; `tilingNumber` is their minimum in $\mathbb N\cup\{\infty\}$.
The minimum is attained for finite inputs, including zero for an empty product. Empty pieces
are allowed and charged, so they cannot improve the minimum.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| Lemma 12.8 | Lemma | 224 / 240 | **Covered.** `IsFoolingSet.card_le_tilingNumber` in [FoolingSet](../CslibFrontier/Computability/Communication/FoolingSet.lean) bounds every arbitrary tiling and hence its minimum. The stronger labelled-piece bound is also available. |
| Theorem 12.10 | Theorem | 224 / 240 | **Covered.** `rank_communicationMatrix_le_tilingNumber` in [Rank](../CslibFrontier/Computability/Communication/Rank.lean) bounds the zero/one matrix rank over any commutative semiring with the strong rank condition, in particular every field. |
| Lemma 12.11 | Lemma | 225 / 241 | **Covered.** `one_div_discrepancy_le_tilingNumber` in [Discrepancy](../CslibFrontier/Computability/Communication/Discrepancy.lean) proves the reciprocal bound for any PMF on finite input sets. Uniform equal bit cubes specialize to the draft's normalization. |

The existing protocol proofs now specialize these general arguments through the leaf partition.
The [checked clients](../CslibFrontierTests/CommunicationTilings.lean) include explicit tilings,
Boolean equality, empty and constant cases, and uniform and nonuniform distributions.
This establishes no protocol-realization theorem for arbitrary tilings and no communication
runtime bound. The book-wide theory/exercise objective remains open under
[#4711](https://github.com/cslib-community/cslib-frontier/issues/4711).

### Corrected spectral discrepancy

This is a bounded formalization update for draft Lemma12.13 (printed225 / PDF241), not a full
chapter audit. Its literal eigenvalue statement remains a source issue under
[#4771](https://github.com/cslib-community/cslib-frontier/issues/4771); the broader chapter
comparison is in [#4764](https://github.com/cslib-community/cslib-frontier/pull/4764).

[Discrepancy/Spectral](../CslibFrontier/Computability/Communication/Discrepancy/Spectral.lean)
proves the corrected $\ell^2$ operator-norm version. For a finite real rectangular matrix,
`Matrix.abs_sum_sum_le_l2_opNorm` bounds an absolute rectangle sum by the norm times the square
roots of the two side sizes. Empty sides and empty index types are permitted. For a Boolean
function on finite nonempty input sets, `discrepancy_uniformOfFintype_le_l2_opNorm` bounds uniform
discrepancy by $\|\operatorname{signMatrix}(f)\|_2/\sqrt{|X||Y|}$; the bit-cube specialization has
denominator $2^n$. The sign convention differs by an overall minus sign from the draft's
`2 M(f) - 1`, which preserves these quantities. This proves no general eigenvalue-magnitude bound.

The [checked clients](../CslibFrontierTests/SpectralDiscrepancy.lean) include a nilpotent sign
matrix with characteristic polynomial `X^2` and a positive normalized rectangle sum `1/4`, a
nonsquare matrix, empty cases and the zero-bit cube. Forster's existing consumers now reuse the
shared matrix estimate; source credit and public theorem statements are retained.
The full book/theory/exercise objective remains open under
[#4711](https://github.com/cslib-community/cslib-frontier/issues/4711).

## Chapter 13: circuit lower bounds

Snapshot: `b91d5151fd7dc665a5e3efcb466077caf44e690d` (2026-11-12), CSLib pin
`ee99dd30bd1a9f466c25a51b39a5cb0bfe4d2342`. All fourteen numbered results were checked on PDF pp. 250–270. Circuit families here are nonuniform; no construction-runtime or uniformity claim is inferred from existence of circuits. Searches included Boolean, monotone, branching-program and graph-depth APIs. General MOD separation and native space simulation are distinct from the special cases below.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 13.1 (parity outside AC⁰) | Theorem | 235 / 251 | **Covered.** `Cslib.Circuits.Boolean.parity_notMem_AC0` in [AC0](../CslibFrontier/Computability/Circuit/Boolean/AC0.lean) gives the nonuniform constant-depth polynomial-size separation for unbounded AND/OR and NOT. |
| 13.2 (Håstad switching) | Lemma | 236 / 252 | **Covered.** `Cslib.Logic.PL.DNF.card_filter_not_cnf_div_card_le` in [SwitchingProbability](../CslibFrontier/Computability/DecisionTree/SwitchingProbability.lean) proves the draft's statement, $\Pr_\rho[f|_\rho$ not an $s$-CNF$]\le((n-t)k^{10}/n)^{s/2}$, for $\rho$ uniform in `PartialAssignment.withFree (Fin n) (n - t)` ($\min(t,n)$ fixed bits, exactly $t$ when $t\le n$) and $f$ expressible as a $k$-DNF, for every $k$ and every $s$ (the draft assumes $s\ge2$). For $k\ne1$ it is derived from the counting form `Cslib.Logic.PL.DNF.card_switching_le` in [Switching](../CslibFrontier/Computability/DecisionTree/Switching.lean), which bounds bad restrictions leaving $\ell$ variables free by $\#R(\ell-s)(4k)^s$, with the binomial ratio bounded directly by `Nat.choose_sub_mul_pow_le` (a stronger form of the corrected Exercise 13.3(a), which is `Nat.choose_add_le_choose_mul_div_pow`; exercise rows 13 §3(a), (b)). For $k=1$, where that count leaves a factor $8^s$, a direct count of the restrictions under which every fixed literal is false and more than $s$ variables stay free gives $(2u/(n+u))^{s+1}\le(u/n)^{s/2}$ with $u=n-t$ (exercise row 13 §3(b)). |
| 13.5 (Razborov–Smolensky) | Theorem | 239 / 255 | **Covered.** `Cslib.Circuits.Boolean.Smolensky.modGate_notMem_AC0Mod` and `compl_modGate_notMem_AC0Mod` in [Smolensky](../CslibFrontier/Computability/Circuit/Boolean/Smolensky.lean) prove $\mathrm{MOD}_p\notin\mathrm{AC}^0[q]$ for all distinct primes $p\neq q$, together with the finite tradeoff `two_mul_two_pow_le_size_of_computes_modGate`. `modGate p` accepts counts $\not\equiv 0 \pmod p$ while its complement accepts counts $\equiv 0 \pmod p$ (`mem_ofSlices_modGate_iff`, `mem_compl_ofSlices_modGate_iff`); `parity_notMem_AC0Mod` is the $p = 2$ specialization. |
| 13.6 (interpolation on the agreement set) | Lemma | 241 / 257 | **Covered.** `Cslib.BitString.exists_agree_of_parity` in [LowDegreeParity](../CslibFrontier/Foundations/BooleanAnalysis/LowDegreeParity.lean), over any field with $2$ invertible (the source's $GF(3)$): if $Q$ of degree at most $D$ agrees with $\prod_iy_i$ (`chi F univ`) on $G$, every function on $G$ agrees there with one of degree at most $\lfloor n/2\rfloor+D$. `Cslib.BitString.lowDegree_eq_signSpan` in [Degree](../CslibFrontier/Foundations/BooleanAnalysis/Degree.lean) identifies degree at most $H$ with `signSpan`, the span of the $\pm1$ monomials $\prod_{i\in I}y_i$, $\lvert I\rvert\le H$, the draft's form. With $D=\lfloor\sqrt n\rfloor$ this is the draft's statement, as the [checked client](../CslibFrontierTests/Computability/Circuit/Boolean/Smolensky.lean) `lemma_13_6` shows. The hypothesis $g$ is a function of degree at most $\sqrt n$ on $\{\pm1\}^n$; a polynomial of degree $\sqrt n$ in the $y_i$ restricts to one, since $y_i^2=1$. |
| 13.9 (monotone clique) | Theorem | 242 / 258 | **Covered.** `Cslib.Circuits.Monotone.two_rpow_sqrt_lt_size` in [Asymptotic](../CslibFrontier/Computability/Circuit/Monotone/Clique/Asymptotic.lean) proves size $>2^{\sqrt k}$ when $2\le k$ and $k^4\le n$. Vertices have the $\binom n2$ distinct undirected edge coordinates. This implies the draft’s exponential bound in its nontrivial range, with explicit stronger constant; the draft omits the necessary exclusion of trivial $k=0,1$. |
| 13.10 (clique-indicator dichotomy) | Lemma | 243 / 259 | **Partial.** `Cslib.Circuits.Monotone.Positive.card_superCliques` in [Positive](../CslibFrontier/Computability/Circuit/Monotone/Clique/Positive.lean) counts positive examples; `Negative.half_le_card_acceptedColorings` in [Negative](../CslibFrontier/Computability/Circuit/Monotone/Clique/Negative.lean) bounds negative acceptance. The exact $0.99$ versus $n^{-\sqrt k/20}$ dichotomy was not located. These lemmas support a different quantitative proof of 13.9. |
| 13.11 (approximating a monotone circuit) | Lemma | 243 / 259 | **Source issue.** The statement introduces size $s$ but imposes no small-size hypothesis, while its proof charges per-gate errors $1/(10s)$ using parameters independent of $s$. The claimed simultaneous $0.9$ approximations require a size restriction and integer parameter conventions. [LowerBound](../CslibFrontier/Computability/Circuit/Monotone/Clique/LowerBound.lean) provides explicit error caps times circuit size (`nonempty_outputApproximator`, `choose_le_or_pow_le_mul_size`); it should not be cited as the unrestricted printed statement. |
| 13.12 (sunflower) | Lemma | 244 / 260 | **Covered.** `Cslib.containsSunflower_of_forall_card_le` in [Sunflower](../CslibFrontier/Foundations/Combinatorics/Sunflower.lean) proves the finite-family bound $(p-1)^\ell\ell!$ with sets of size at most $\ell$ and distinct petals. This is the auxiliary combinatorial lemma itself, not just coverage by the final clique theorem. |
| 13.13 (Yao–Beigel–Tarui) | Theorem | 247 / 263 | **Covered.** `Cslib.Circuits.Boolean.exists_symAnd_of_mem_ACC0` in [ACC0](../CslibFrontier/Computability/Circuit/Boolean/SymAnd/ACC0.lean) gives quasipolynomial-size SYM∘AND with polylogarithmic bottom fan-in. The printed statement uses OR gates; input complementation and the dual symmetric output convert AND to OR without changing these bounds. The library does not certify the construction runtime. |
| 13.14 (Valiant depth reduction) | Lemma | 247 / 263 | **Covered.** `Cslib.IsGrading.exists_sdiff` in [DepthReduction](../CslibFrontier/Foundations/Combinatorics/DepthReduction.lean) removes edges $F$ with $K\#F\le r\#E$ from a $2^K$-level grading, leaving $2^{K-r}$ levels, for $r\le K$. This is the combinatorial depth-reduction lemma with explicit integer parameters; interpreting circuit depth as edge depth requires one extra vertex level and power-of-two rounding. The draft’s real $km/\log d$ edge count is an upper bound, not an exact cardinality or a claim at $d=1$. |
| 13.15 (space to branching programs) | Theorem | 248 / 264 | **Partial (space measure).** `Cslib.Complexity.DSPACE.exists_branchingProgram_of_log_le`, `DSPACE.exists_branchingProgram`, `DSPACE.exists_branchingProgram_of_log_add_one_le`, `DSPACE.exists_branchingProgram_slice` and `L.exists_branchingProgram` in [BranchingProgram/Space](../CslibFrontier/Computability/BranchingProgram/Space.lean) ([#5462](https://github.com/cslib-community/cslib-frontier/issues/5462)): every $A \in \mathrm{DSPACE}\;enc\;S$ with $S(n) \ge \lfloor\log_2 n\rfloor$ has, at every input length $n$, a deterministic acyclic variable-query branching program `P : BranchingProgram (Fin n) Bool` ([BranchingProgram/Basic](../CslibFrontier/Computability/BranchingProgram/Basic.lean)) of size at most $c^{\max(S(n), 1)}$ (and at most $c^{S(n)}$ whenever $1 \le S(n)$, in particular for $n \ge 2$ or $S(n) \ge \lfloor\log_2 n\rfloor + 1$) computing `Language.encodesMember enc A n` on all encoded instances of length $n$ (and `L.slice n` on all $2^n$ bit strings when `enc = encBits`). The printed theorem bounds size by $c^{S(n)}$ for a constant $c > 1$ (often paraphrased asymptotically as $2^{O(S(n))}$). In our native model, `not_exists_size_le_one_eval_eq_firstBit_slice` in [SpaceBranchingProgram](../CslibFrontierTests/SpaceBranchingProgram.lean) is a checked native boundary witness at $n = 1, S(1) = 0 \ge \lfloor\log_2 1\rfloor = 0$: `FirstBit` is decided in `DSPACE encBits 0` by a 0-work-tape machine, is nonconstant on $\{0,1\}^1$, and no branching program of size $\le 1 = c^{S(1)}$ can compute `FirstBit.slice 1` (`BranchingProgram.eval_eq_of_size_le_one`); whether the same pointwise $n = 1, S(1) = 0$ boundary applies to the source's ever-nonblank $\mathbf{SPACE}(S)$ and $\log n$ conventions depends on whether those conventions allow $S(1) = 0$ on a read-only input tape (logged provisionally in [#4771](https://github.com/cslib-community/cslib-frontier/issues/4771#issuecomment-6881511481)). The compiler `Turing.MultiTapeTM.toBranchingProgram` uses timed bounded configuration cores `SpaceConfigNode` over the configuration-counting horizon $T = (n+2)\,\mathrm{storageBound}\,\mathrm{Bool}\,\mathrm{State}\,k\,s$, with explicit base `spaceBranchingProgramBase k State c₁ c₂` depending on tape count $k$, state count $|\mathrm{State}|$, binary work-tape alphabet `Bool`, and linear space constants $c_1, c_2$. Space in `DSPACE` counts visited work-tape cells rather than the draft's ever-nonblank cells, which is a stronger premise on $\mathbf{SPACE}(S)$ (under the draft's ever-nonblank $\mathbf{SPACE}(S)$ convention the premise is degenerate: every decidable problem has constant space, see [collapse](#ever-nonblank-space-collapses); no branching-program counterexample is claimed). [Checked clients](../CslibFrontierTests/SpaceBranchingProgram.lean). |
| 13.16 (Barrington) | Theorem | 248 / 264 | **Covered.** `Cslib.Circuits.Boolean.NC_one_eq_polyLength_perm_five` and `NC_one_eq_polyLength_end` in [BarringtonClass](../CslibFrontier/Computability/Circuit/Boolean/BarringtonClass.lean) give nonuniform NC¹ exactly as polynomial-length width-five permutation/general transformation programs. Width is fixed, so length and total layered program size differ only by a constant factor. |
| 13.17 (monotone perfect-matching depth) | Theorem | 249 / 265 | **Covered.** `Cslib.Circuits.Monotone.le_mul_eformulaDepth_bipartitePerfectMatching_add` in [BipartiteMatching](../CslibFrontier/Computability/Circuit/Monotone/BipartiteMatching.lean) gives $n\le2^{13}D+2^{14}$ for monotone formulas on subgraphs of $K_{n,n}$. Unfolding a bounded-fan-in monotone circuit into a formula preserves depth ([Unfolding](../CslibFrontier/Computability/Circuit/Unfolding.lean)); restricting general graphs to bipartite graphs transfers the obstruction. Thus even this restricted family excludes logarithmic monotone depth. This does not concern unbounded-fan-in depth. |
| 13.18 (Karchmer–Wigderson) | Theorem | 250 / 266 | **Covered.** `Cslib.Circuits.Boolean.formulaDepth_eq_ecomplexity` in [KarchmerWigderson](../CslibFrontier/Computability/Circuit/Boolean/KarchmerWigderson.lean) gives equality for $n\ge1$, with binary AND/OR depth and free negations. Formula/circuit unfolding preserves that depth. The game outputs any differing coordinate, not necessarily a $0$-to-$1$ coordinate; the oriented relation belongs to the monotone variant. Zero arity is excluded because the output-coordinate type is empty. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 13.3, Definition 13.3 (modular gates MOD_m) | Definition | 239 / 255 | **Covered.** `Cslib.Circuits.Boolean.modGate` in [ModGates.lean](../CslibFrontier/Computability/Circuit/Boolean/ModGates.lean). |
| 13.4, Definition 13.4 (ACC⁰) | Definition | 239 / 255 | **Covered.** `Cslib.Circuits.Boolean.ACMod` in [DepthClasses.lean](../CslibFrontier/Computability/Circuit/Boolean/DepthClasses.lean) and `Cslib.Circuits.Boolean.ACC0` in [ACC0/Basic.lean](../CslibFrontier/Computability/Circuit/Boolean/ACC0/Basic.lean). |
| 13.7, Definition 13.7 (monotone Boolean functions) | Definition | 242 / 258 | **Covered.** Order-theoretic monotonicity (`Monotone` in Mathlib over pointwise `Bool` order) and monotone circuits `Cslib.Circuits.Monotone.Op` in [Monotone/Basic.lean](../CslibFrontier/Computability/Circuit/Monotone/Basic.lean). |



### What the existing circuit API establishes

- The parity, monotone-clique, Barrington and Karchmer–Wigderson endpoints have explicit finite or class-level statements.
- Valiant’s combinatorial edge-deletion lemma and the native $\mathrm{DSPACE}(S)$ to $2^{O(S)}$-size deterministic branching-program compiler (`MultiTapeTM.toBranchingProgram`, `DSPACE.exists_branchingProgram_of_log_le`) are present.
- The polynomial approximation and switching APIs support lower bounds but do not automatically verify every quantitative auxiliary lemma in the draft.

## Chapter 14: algebraic computation models

Snapshot: `b33272859bedf13f13abe0a6e841a56b41807d5f` on 2026-11-12, with CSLib pin
`ee99dd30bd1a9f466c25a51b39a5cb0bfe4d2342`. All eight numbered result headings in the chapter
were checked against the extracted draft text, including the two claims under 14.7.
Library inspection covers the arithmetic circuit modules linked below and neighboring model
modules; searches also checked pinned CSLib and Mathlib for the named algebraic models and
results. Negative search results are qualified: they are not proofs of semantic absence from
every possible general theorem. No whole-library semantic or axiom-dependency audit is claimed.
Here $\kappa(S)$ denotes the draft's component count, not the number of points in $S$.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 14.7, determinant part | Theorem | 258 / 274 | **Source issue; nearby infrastructure.** The literal arbitrary-circuit claim fails the degree check below. Determinant membership in VP and a permanent-to-determinant construction do not establish a corrected formula-universality theorem. |
| 14.7, permanent part | Theorem | 258 / 274 | **Partial; source conventions need correction.** Permanent membership, formula simulation and a single-entry selector gadget are present. Full completeness remains [#321](https://github.com/cslib-community/cslib-frontier/issues/321). |
| 14.11 | Theorem | 259 / 275 | **Endpoint not located.** Depth $O(n^5)$ algebraic computation trees for real subset sum; ordinary binary subset-sum reductions are a different model. |
| 14.14 | Theorem | 260 / 276 | **Endpoint not located.** At least $n!$ components of the real element-distinctness region. This is a topology result, independent of building a machine model. |
| 14.15 (Ben-Or) | Theorem | 260 / 276 | **Endpoint not located; model convention needed.** The draft bound is $C(W)=\Omega(\log\max\{\kappa(W),\kappa(\mathbb R^n\setminus W)\}-n)$. Tree operations, branch costs and the component-count convention must be fixed first. |
| 14.16 | Lemma | 261 / 277 | **Endpoint not located; depends on the tree model.** At depth $d$, at most $2^d$ projected pieces given by at most $d$ degree-two constraints with $d$ auxiliary variables, before the stated disequality-elimination step. Existing polynomial syntax alone does not supply this path translation. |
| 14.18 (Milnor–Thom consequence) | Theorem | 261 / 277 | **Endpoint not located.** The displayed bound is $\kappa(S)\le D(2D-1)^{n+h-1}$ for degree-$D$ constraints in $n$ variables, with $m$ equalities and $h$ inequalities, independent of $m$. Exact constraint/degree hypotheses need a precise source formulation; this is a general mathematics prerequisite for 14.15. |
| 14.23 (BSS) | Theorem | 264 / 280 | **Endpoint not located; model convention needed.** Completeness of the specified binary-coefficient common-root problem for the binary-input part of nondeterministic complex computation. Polynomial-calculus/Nullstellensatz proof systems do not prove this computational claim. |
| 14.25 | Theorem | 265 / 281 | **Endpoint not located; source proof needs repair.** Mandelbrot undecidability for the chapter's complex-machine model. The draft's dimension argument cannot be accepted as a general claim about countable unions of semialgebraic sets. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 14.4, Definition 14.4 (AlgP / VP) | Definition | 257 / 273 | **Partial.** `Cslib.Circuits.Arithmetic.VP` in [Arithmetic/VP.lean](../CslibFrontier/Computability/Circuit/Arithmetic/VP.lean) defines Valiant's `VP` via polynomial-size arithmetic circuits of polynomial degree (whereas the draft's Definition 14.4 writes arithmetic *formulae*). |
| 14.5, Definition 14.5 (AlgNP / VNP) | Definition | 257 / 273 | **Covered.** `Cslib.Circuits.Arithmetic.VNP` in [Arithmetic/VNP.lean](../CslibFrontier/Computability/Circuit/Arithmetic/VNP.lean). |
| 14.6, Definition 14.6 (projection reduction) | Definition | 258 / 274 | **Covered.** `Cslib.Circuits.Arithmetic.IsProjection` and `Cslib.Circuits.Arithmetic.PolynomialFamily.IsPProjection` in [Arithmetic/VP.lean](../CslibFrontier/Computability/Circuit/Arithmetic/VP.lean). |
| 14.8, Definition 14.8 (algebraic computation tree) | Definition | 258 / 274 | **Not located.** Real algebraic computation trees with sign branching are not formalized (see row 14.15). |
| 14.12, Definition 14.12 (algebraic computation tree complexity C(W)) | Definition | 260 / 276 | **Not located.** Depends on Definition 14.8. |
| 14.13, Definition 14.13 (connected components #(S)) | Definition | 260 / 276 | **Covered.** Standard path-connected components in Mathlib (`IsPathConnected` / `pathComponent`); no Ben-Or algebraic-tree consumer is formalized yet. |
| 14.21, Definition 14.21 (P_ℂ and NP_ℂ) | Definition | 263 / 279 | **Not located.** Blum–Shub–Smale machines over $\mathbb{C}$ are not formalized (see row 14.23). |
| 14.22, Definition 14.22 (0-1-NP_ℂ) | Definition | 263 / 279 | **Not located.** Depends on Definition 14.21. |
| 14.24, Definition 14.24 (Mandelbrot set decision problem) | Definition | 265 / 281 | **Not located.** Not defined in `CslibFrontier` (see row 14.25). |


### What the existing algebraic API establishes

All names in this paragraph are in `Cslib.Circuits.Arithmetic`, except the two explicitly
qualified `Cslib.Circuits.Formula` results.

- [Determinant.lean](../CslibFrontier/Computability/Circuit/Arithmetic/Determinant.lean):
  `exists_circuit_det` bounds the gate count by $3n^4+4$ over a commutative ring;
  `detFamily_mem_VP` supplies membership in circuit-based VP. These are algorithms for the
  determinant, not simulations of every small circuit by a small determinant.
- [DeterminantalComplexity.lean](../CslibFrontier/Computability/Circuit/Arithmetic/DeterminantalComplexity.lean):
  `isProjection_permanent_det_two_pow_sub_one` represents the size-$n$ permanent by a determinant
  of dimension $2^n-1$ over every commutative ring. Its module documentation explicitly leaves
  general determinantal universality unformalized.
- [Permanent.lean](../CslibFrontier/Computability/Circuit/Arithmetic/Permanent.lean):
  `permFamily_mem_VNP` proves membership over every commutative ring, not hardness.
- [Permanent/Formula.lean](../CslibFrontier/Computability/Circuit/Arithmetic/Permanent/Formula.lean):
  `Cslib.Circuits.Formula.isProjection_permanent` and `isProjection_permanent_toCircuit` simulate
  a formula by dimension `F.size + 1`, over every commutative semiring. Here `size` counts
  operation nodes, including constants; sharing a subexpression in a circuit is different.
- [Permanent/BooleanSum.lean](../CslibFrontier/Computability/Circuit/Arithmetic/Permanent/BooleanSum.lean):
  `isProjection_booleanSum_entry_permanent` eliminates a selector occurring in exactly one
  entry, using an explicit scalar `half` with `2 * half = 1` and one extra matrix dimension.
  Repeated-selector elimination and full VNP-hardness are explicitly outstanding.

The draft's Definition 14.4 uses formula witnesses for `AlgP`; the library's
[VP](../CslibFrontier/Computability/Circuit/Arithmetic/VP.lean) and
[VNP](../CslibFrontier/Computability/Circuit/Arithmetic/VNP.lean) use circuits. No equivalence
bridge was identified in this audit. The draft's Definition 14.6 also allows only substitutions
from $0,1,x_i$, whereas library `IsProjection` permits arbitrary scalar constants. This matters:
a permanent with only $0,1,x_i$ substituted has nonnegative real coefficients and cannot yield
the constant $-1$, although the preceding draft arithmetic model permits $-1$ as a constant.
The field convention also needs correction: the standard permanent-completeness target in
[#321](https://github.com/cslib-community/cslib-frontier/issues/321) excludes characteristic two;
the draft's bundled statement does not say so. These differences prevent declaring 14.7 covered
merely by finding a similarly named theorem.

### Checked degree obstruction to literal 14.7

The draft says that an arbitrary circuit of size $u$ projects to a determinant “on $u+2$
variables.” Even interpreting $u+2$ generously as matrix dimension fails for unrestricted
circuits: four squarings compute $X^{16}$, but a determinant of dimension at most six has degree
at most six, and variable/scalar projection cannot raise degree.

[AroraBarakAlgebraic.lean](../CslibFrontierTests/AroraBarakAlgebraic.lean) checks this over every
nontrivial commutative ring, using `exists_circuit_pow_two_pow`, `totalDegree_projection_le`
and `totalDegree_det_genericMatrix_le`. The witness has size at most four and is not a
projection of a determinant of dimension **its actual size plus two**. Inputs are free;
these are formal polynomials, not polynomial functions identified by evaluation on a finite
field. Run from the repository root:

```bash
scripts/build.sh --wfail --iofail CslibFrontierTests.AroraBarakAlgebraic
```

A formula/circuit typo is plausible in context, but this audit does not silently replace the
source claim or assert a corrected universality theorem. The draft's lack of a degree bound
makes the unrestricted statement unsuitable as a formalization target.

### Other source and model boundaries

The chapter describes addition/subtraction as free in its computation-tree model but later
uses depth to count leaves and constraints. A formal model must state which branch and
arithmetic operations contribute to depth and why those counting bounds hold. The draft's
Definition 14.13 describes path connectivity; a port using Mathlib's connected components must
supply the relevant equivalence, rather than conflate the notions by definition.

For 14.23, specify input polynomial encodings, allowed field constants, witnesses and the
reduction before claiming BSS completeness. The existing Boolean-root Nullstellensatz
[proof-system results](../CslibFrontier/Logics/Propositional/Algebraic/Boolean.lean) concern
refutations with Boolean axioms, not this common-complex-root decision problem.

For 14.25, the sketch's asserted dimension consequence is invalid for semialgebraic sets in
general: the complex plane, viewed as the real plane, is already semialgebraic of dimension
two. A correct argument needs the precise equality-test/algebraic-machine restrictions and a
suitable topological obstruction. This observation does not refute the intended undecidability
result; it prevents using the draft sketch as a complete proof.

## Exercises establishing new theory

The scope includes exercises whose endpoints develop theory, as clarified by Christian
Reitwiessner; routine practice is not a formalization target. An exercise already implied by
an existing theorem should be mapped to that theorem rather than reproved. Exercise numbers
must be pinned to the source chapter, including subparts; placeholders do not supply a precise
mathematical specification. The exercises of all other chapters are classified in the companion
[exercise inventory](arora-barak-2007-exercises.md), which supersedes the first-inventory
remark below the Chapter 14 table.

Chapter 11 Exercise 2 appears on printed p. 218/PDF p. 234.

| Exercise | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 11 §2 | Exercise | 218 / 234 | Adjacent-pair blocks: sensitivity versus block sensitivity. **Covered for every length n ≥ 4.** [AdjacentPair](../CslibFrontier/Computability/QueryComplexity/AdjacentPair.lean) defines `Cslib.BitString.adjacentPairSqrt n` with `k = Nat.sqrt n` balanced contiguous blocks of sizes `n / k + [i < n % k]` (not only squares); a block accepts exactly two adjacent true bits, overlapping choices such as `0110` included. `adjacentPairSqrt_measures` proves $k\le s(f_n)\le3k$, $n\le3\,bs(f_n)$ and $bs\le C\le D\le n$ for the native measures, hence $s=\Theta(\sqrt n)$ and $bs=C=D=\Theta(n)$. General unequal-block bounds (`sensitivity_adjacentPairBlocks_le`: $s\le\max(3k,M)$; `sum_half_le_blockSensitivity_adjacentPairBlocks`: $\sum_b\lfloor m_b/2\rfloor\le bs$) sit in [Blocks](../CslibFrontier/Computability/QueryComplexity/AdjacentPair/Blocks.lean), on the shared OR-of-blocks count in [OrBlocks](../CslibFrontier/Computability/QueryComplexity/OrBlocks.lean). For $n=0$ the function is constantly false; for $1\le n\le3$ it is one block. No exact values (such as $D=n$) are claimed. [Clients](../CslibFrontierTests/AdjacentPair.lean). |

The six exercise prompts at the end of Chapter 14 all appear on printed p. 265/PDF p. 281.
Their current dispositions are:

| Exercise | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 14 §1 | Exercise | 265 / 281 | Finite-field arithmetic versus Boolean circuits up to constant factors. **Covered for the explicit value/size conventions:** [Boolean/FiniteSimulation.lean](../CslibFrontier/Computability/Circuit/Boolean/FiniteSimulation.lean) supplies a fixed logarithmic-width encoding and an all-output Boolean simulation over every finite nonempty carrier, with constant gate factor for each fixed carrier. [Boolean/ArithmeticRing.lean](../CslibFrontier/Computability/Circuit/Boolean/ArithmeticRing.lean) gives the reverse zero/one-input value simulation with factor five over any ring. Constants count as gates and wires are free. Correctness of the forward direction is on valid encoded inputs; no uniform compiler runtime or formal-polynomial identity is asserted. The earlier [GF(2) simulations](../CslibFrontier/Computability/Circuit/Boolean/Arithmetic.lean) have factors three and four. |
| 14 §2 | Exercise | 265 / 281 | Circuit depth versus exponential-size straight-line programs. **Source specification needed:** the short prompt does not fix the two directions, costs or parameter relation sufficiently for a formal endpoint. |
| 14 §3 | Exercise | 265 / 281 | The draft only asks “Bauer-Strassen lemma?” **Source specification needed:** select and cite a precise differentiation theorem before implementation; do not silently repair the name and infer a statement. |
| 14 §4 | Exercise | 265 / 281 | Algebraic-machine time to computation-tree depth. **Source issue:** the prompt uses running-time parameter `T` and concludes depth `O(d)` without defining `d`. A corrected endpoint also needs the absent machine/tree model. |
| 14 §5 | Exercise | 265 / 281 | Real BSS computation with arbitrary-precision sign tests decides `P/poly`. **Endpoint not located:** specify the real constants, branch operations and binary-language interface before claiming the circuit-family decoding argument. |
| 14 §6 | Exercise | 265 / 281 | The draft only asks “Shamir's trick?” **Source specification needed:** no exact algorithm, machine model or bound is given in the exercise. |

This is a first exercise inventory, not a complete classification of every chapter's exercises.
The GF(2) simulations concern values in `Bool`'s Boolean ring and use existing gate replacement
and four-gate XOR synthesis. Those two-element lemmas alone do not establish the general
finite-field endpoint: that endpoint instead combines the fixed finite encoding with the
ring simulation, as in the row above. These are value and gate-size results, without uniform
compiler-runtime or formal-polynomial-identity claims. The checked clients in
[BooleanArithmetic](../CslibFrontierTests/BooleanArithmetic.lean) and
[BitBlastEncoding](../CslibFrontierTests/BitBlastEncoding.lean) include odd characteristic,
multiple outputs, unused code words, zero-width encoding and zero-cost wiring. The remaining
theoretical exercises stay under
[#4711](https://github.com/cslib-community/cslib-frontier/issues/4711).

## Chapter 15: average-case complexity

Snapshot: `b91d5151fd7dc665a5e3efcb466077caf44e690d` (2026-11-12), CSLib pin
`ee99dd30bd1a9f466c25a51b39a5cb0bfe4d2342`. All four numbered results were checked on PDF pp. 286–296. In this draft Chapter 15 is average-case complexity; proof complexity is in Chapter 21. The current APIs use length-indexed ensembles and native multitape polynomial-time predicates with explicit encodings, rather than silently identifying them with the chapter’s single distribution on all finite words.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 15.7 (average-time reduction closure) | Theorem | 274 / 290 | **Partial.** `Cslib.Complexity.DistReduction.mem_AvgP` in [Reduction](../CslibFrontier/Computability/Complexity/Classes/AverageCase/Reduction.lean) transfers errorless polynomial-time schemes with unary accuracy parameter, under an explicit polynomial length map and domination. Equivalence with the draft’s moment-based average polynomial time over a single distribution is not supplied. [#2865](https://github.com/cslib-community/cslib-frontier/issues/2865) explicitly retains that equivalence as remaining work. |
| 15.8 (Levin completeness) | Theorem | 275 / 291 | **Partial.** `Cslib.Complexity.BoundedHalting.distComplete_problem` in [Completeness](../CslibFrontier/Computability/Complexity/Classes/AverageCase/Completeness.lean) proves the ensemble version of DistNP completeness (landed [#3061](https://github.com/cslib-community/cslib-frontier/pull/3061)). Its padded clock and self-delimiting machine/code header, witness convention and per-length distribution differ from the draft’s $(M,x,1^t,1^\ell)$ and global product distribution. No equivalence of those precise distributional problems was verified; [#2865](https://github.com/cslib-community/cslib-frontier/issues/2865) owns the average-case framework. |
| 15.9 (peak elimination) | Lemma | 275 / 291 | **Partial.** `Cslib.Complexity.Compression.compress_polyTime`, `length_compress_le`, `two_pow_length_compress_mul_le` and `compress_injective` in [Compression](../CslibFrontier/Computability/Complexity/Classes/AverageCase/Compression.lean) prove the bounds for each fixed input length. Injectivity is only within a length, not the global injectivity in the draft. `BoundedHalting.code` adds a framed length prefix for global injectivity, changing the claimed $|g(x)|\le|x|+1$ bound. [#2865](https://github.com/cslib-community/cslib-frontier/issues/2865) tracks the framework differences. |
| 15.11 (heuristic reduction closure) | Theorem | 277 / 293 | **Partial.** `Cslib.Complexity.DistReduction.mem_HeurP` in [Reduction](../CslibFrontier/Computability/Complexity/Classes/AverageCase/Reduction.lean) transfers polynomial-time heuristic schemes for length-indexed ensembles and explicit accuracy. The draft instead uses one global distribution, its heuristic definition and a polynomially honest reduction; equivalence of these contracts was not located. [#2865](https://github.com/cslib-community/cslib-frontier/issues/2865) is the existing framework owner. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 15.2, Definition 15.2 (distributional problem) | Definition | 270 / 286 | **Partial.** `Cslib.Complexity.DistProblem` and `Cslib.Complexity.DistNP` in [Distributional.lean](../CslibFrontier/Computability/Complexity/Classes/AverageCase/Distributional.lean) use length-indexed ensembles (`Cslib.Complexity.Ensemble` in [Ensemble.lean](../CslibFrontier/Computability/Complexity/Classes/AverageCase/Ensemble.lean)) rather than a single global distribution over $\{0,1\}^*$. |
| 15.4, Definition 15.4 (polynomial on average and distP) | Definition | 273 / 289 | **Partial.** `Cslib.Complexity.AvgP` and `Cslib.Complexity.DistProblem.IsErrorlessScheme` in [Distributional.lean](../CslibFrontier/Computability/Complexity/Classes/AverageCase/Distributional.lean) define errorless heuristic schemes over ensembles rather than Levin's moment-based single-distribution condition (see row 15.7). |
| 15.5, Definition 15.5 (pushforward distribution f ∘ D) | Definition | 273 / 289 | **Covered.** `PMF.map` (Mathlib/CSLib) and ensemble pushforward in [AverageCase/Reduction.lean](../CslibFrontier/Computability/Complexity/Classes/AverageCase/Reduction.lean). |
| 15.6, Definition 15.6 (distributional reduction) | Definition | 274 / 290 | **Partial.** `Cslib.Complexity.DistReduction` in [AverageCase/Reduction.lean](../CslibFrontier/Computability/Complexity/Classes/AverageCase/Reduction.lean) formalizes ensemble reductions with polynomial length maps and domination rather than a single global distribution. |
| 15.10, Definition 15.10 (heuristic polynomial time) | Definition | 276 / 292 | **Partial.** `Cslib.Complexity.HeurP` and `Cslib.Complexity.DistProblem.IsHeuristicScheme` in [Distributional.lean](../CslibFrontier/Computability/Complexity/Classes/AverageCase/Distributional.lean) use length-indexed ensembles with explicit unary accuracy parameter. |
| 15.12, Definition 15.12 (polynomial-time samplable distributions) | Definition | 278 / 294 | **Partial.** `Cslib.Complexity.Ensemble.PSamp` in [Ensemble.lean](../CslibFrontier/Computability/Complexity/Classes/AverageCase/Ensemble.lean) formalizes polynomial-time samplable length-indexed ensembles. |



## Chapter 16: derandomization and extractors

Snapshot: `b91d5151fd7dc665a5e3efcb466077caf44e690d` on 2026-11-12, with CSLib pin
`ee99dd30bd1a9f466c25a51b39a5cb0bfe4d2342`. The chapter has **30 numbered results**,
including its expander and connectivity sections. Headings were checked in the PDF text across
PDF pages 297–336, rather than counting references to results as additional headings; ambiguous
formulas were checked against the page image. Printed locators below give the absolute printed
page, e.g. `p16.4 (284)` is recorded as 284. Definitions, remarks and unnumbered claims are not
additional rows. Searches inspected the NW, BPP derandomization, arithmetic PIT, MA, logspace,
expander, extractor and probability modules, plus the pinned CSLib and Mathlib named-result
searches. An **Endpoint not located** means this search found no endpoint, not a proof of semantic
absence. No Lean builds, checked new clients or whole-library dependency audit were performed.

The library's uniform classes use native multitape machines with explicit embeddings
$\alpha\hookrightarrow\mathrm{List\ Bool}$; running time is measured in encoded input length.
Its Boolean hardness is nonuniform De Morgan gate complexity, counting constants and negations.
A finite generator/security theorem alone supplies neither a native runtime certificate nor a
simulation of a space-bounded machine. These distinctions apply throughout both chapters.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 16.4 (PRGs give deterministic simulation) | Lemma | 284 / 300 | **Partial.** Definition 16.2 is `ExponentialTimePRG` ([CanonicalDerandomizer](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization/CanonicalDerandomizer.lean)). Conditional result: [`BPTIME_subset_DTIME_of_exponentialTimePRG_of_growth`](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization/GeneralTime.lean) proves `BPTIME enc (S ∘ ℓ) ⊆ ⋃ c, DTIME enc (2^(c ℓ(n)))` for every $\ell$ computable from $n$ in unary in polynomial time and every instance encoding, under two hypotheses the source does not make: growth $S(O(\ell))\ge c\,S(\ell)$ (for every $c$ some $d$ has $cS(m)\le S(d(m+1))$; true for polynomial, $2^{\ell^\epsilon}$ and $2^{\epsilon\ell}$ stretch) and $n\le S(\ell(n))$. It rests on the general seed-length step `CanonicalDerandomizer.exists_mem_DTIME_of_mem_BPTIME`. **Open** ([#5452](https://github.com/cslib-community/cslib-frontier/issues/5452)): the lemma without these hypotheses. Under the library's $O(T)$ `BPTIME` (Definition 7.2) the printed proof leaves a constant-factor gap: a machine of time $cS(\ell(n))$ may toss more than $S(\ell(n))$ coins, and the hardwired circuit has $O((n+S(\ell(n)))^2)$ gates. This shows only that the printed proof fails under these conventions, not that the lemma is false; whether the source's own conventions (exact time, an explicit coin budget) avoid the gap is unresolved (see [#4771](https://github.com/cslib-community/cslib-frontier/issues/4771)). |
| 16.6 (three derandomization regimes) | Theorem | 285 / 301 | **Covered.** For an `ExponentialTimePRG` (Definition 16.2) and every instance encoding: (1) [`P_eq_BPP_of_exponentialTimePRG`](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization/CanonicalDerandomizer.lean) proves `P enc = BPP enc` from $S(\ell)\ge2^{\epsilon\ell}$ for all large $\ell$, through Goldreich's Theorem 8.16; (2) [`BPP_subset_quasiPoly_of_exponentialTimePRG`](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization/GeneralTime.lean) proves `BPP enc ⊆ ⋃ c, DTIME enc (2^((log₂ n)^c))` from $S(\ell)\ge2^{\ell^\epsilon}$ for all large $\ell$; (3) [`BPP_subset_DTIME_two_pow_rpow_of_exponentialTimePRG`](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization/GeneralTime.lean) proves `BPP enc ⊆ ⋂ ε > 0, DTIME enc (2^⌈n^ε⌉)` from super-polynomial $S$ ($\ell^a\le S(\ell)$ for all large $\ell$, for every $a$). The lower bounds on $S$ need hold only for large $\ell$, which covers any rounding. The draft derives the corollaries from Lemma 16.4; (2) and (3) here follow from the seed-length step `CanonicalDerandomizer.exists_mem_DTIME_of_mem_BPTIME` with seeds of polylogarithmic length (an integer exponent $e$ with $1/e<\epsilon$) and of $\lfloor n^{1/d}\rfloor+K$ bits respectively. These have polynomial slack over the polynomial time of a `BPP` problem, so no growth hypothesis on $S$ is needed. Parts (2) and (3) were source-checked against the draft (Definition 16.2, printed 283 / PDF 299; Corollary 16.6, printed 285 / PDF 301) by an outside-fleet reviewer in [PR #5982](https://github.com/cslib-community/cslib-frontier/pull/5982#pullrequestreview-5933114452); neither adds a growth premise. Definition 16.2's requirement that $S$ be polynomial-time computable is not used, so the record omits it. `Cslib.Complexity.P_eq_BPP_of_isAverageCaseHard` in [BPP/Derandomization](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization.lean) gives the exponential average-case hardness consequence; the conclusion of regime (3) from polynomial-time circuit-secure generators is `BPP_subset_DTIME_two_pow_rpow_of_polyStretch_circuitSecurePRG` and `BPP_subset_DTIME_two_pow_rpow_of_nonuniformPRG` in [CircuitPRG](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization/CircuitPRG.lean) (see row 10.17). |
| 16.10 (consequences of NW) | Theorem | 287 / 303 | **Partial.** The preceding `P_eq_BPP_of_isAverageCaseHard` proves the exponential special case for eventual hardness $2^{\lfloor n/c\rfloor}$ of a language in `E encBits`, for every instance encoding. [NW/Derandomization](../CslibFrontier/Crypto/Primitives/PRG/NisanWigderson/Derandomization.lean) supplies greedy designs and finite fooling. The general $S(\epsilon\ell)^\epsilon$ generator theorem and the other two regimes were not located. Remark 16.12 explicitly says the book proves a weaker seed/hardness tradeoff, so its proof must not be cited as the stronger theorem verbatim. |
| 16.13 (one-bit generator) | Lemma | 288 / 304 | **Partial.** `Cslib.Crypto.PRG.Generator.advantage_le_sum_predictionAdvantage` in [NextBit](../CslibFrontier/Crypto/Primitives/PRG/NextBit.lean) supplies the hybrid bound. No separately packaged $z\mapsto z\mathbin\circ f(z)$ generator with the draft's $n^4$ hardness and uniform exponential-time certificate was located. Small lengths require the usual eventual/asymptotic convention. |
| 16.14 (Yao next-bit theorem, 10.12 restated) | Theorem | 288 / 304 | **Partial.** [NextBit](../CslibFrontier/Crypto/Primitives/PRG/NextBit.lean), `Cslib.Crypto.PRG.Generator.advantage_le_sum_predictionAdvantage`, bounds the advantage of any test by the sum of the advantages of the $m$ predictors that `nextBitPredictor` builds from it, so error $\delta$ per predictor gives $m\delta$. The [uniform strict-PPT equivalence](../CslibFrontier/Crypto/Computational/PseudorandomGenerator/NextBit.lean) gives polynomial-time predictors for length-regular stretching word generators. The draft's circuit-size-$2S$ versus $S$ bound remains open. The draft also uses an unexplained $n$ in $S>10n$ while the output length is $m$. |
| 16.15 (two-bit generator) | Lemma | 289 / 305 | **Partial.** The same next-bit API provides the hybrid ingredient; fixing the independent first block is not separately packaged as the two-bit construction with uniform runtime. Odd input lengths and finitely many small lengths need conventions. |
| 16.18 (construction of designs) | Lemma | 291 / 307 | **Partial: size half proved; the running time on input $(\ell,d,n)$ is not stated.** `Cslib.Crypto.PRG.NisanWigderson.natCeil_rpow_le_length_greedyMasks` in [GreedyDesignSize.lean](../CslibFrontier/Crypto/Primitives/PRG/NisanWigderson/GreedyDesignSize.lean): for $d<n$ and $10n^2<\ell d$ (the draft's $\ell>10n^2/d$, which is undefined at $d=0$), the draft's greedy algorithm `greedyMasks ℓ n d` finds at least $\lceil2^{d/10}\rceil$ sets. `Design.greedy` turns them into a `Design ℓ n d ⌈2^(d/10)⌉₊`, i.e. sets of size $n$ with pairwise intersections $\le d$, as in Definition 16.17. The integer rounding is the ceiling of the real power. In fact `two_pow_succ_le_length_greedyMasks` gives $2^{d+1}$ sets, by counting (`choose_le_length_greedyMasks_mul`) rather than the draft's Chernoff argument. **Remaining:** the claim that $A$ runs in $2^{O(\ell)}$ steps on input $(\ell,d,n)$. [Generator](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization/Generator.lean) has `computableInPolyTime_greedyMasks`, which is polynomial time only on inputs whose length polynomially bounds $2^\ell$, not a time bound on the unpadded parameters. [Checked client](../CslibFrontierTests/GreedyDesignSize.lean). |
| 16.19 (NW pseudorandomness) | Lemma | 291 / 307 | **Partial.** `Cslib.Crypto.PRG.NisanWigderson.toReal_realExperiment_sub_toReal_idealExperiment_lt` in [NW/Circuit](../CslibFrontier/Crypto/Primitives/PRG/NisanWigderson/Circuit.lean) proves reconstruction with circuit cost $S+m(2^a(2a+3)+1)+1$ and prediction advantage $\epsilon/m$. This is a concrete finite NW theorem, but the draft's $H_{\rm avg}/10$ size guarantee from just $2^d<\sqrt{H_{\rm avg}}$ is not the stated library corollary. |
| 16.21 (BPP = P implies lower bounds) | Theorem | 293 / 309 | **Endpoint not located.** Searches of PIT, arithmetic-circuit and class modules found no Kabanets–Impagliazzo disjunction. [#891 M4](https://github.com/cslib-community/cslib-frontier/issues/891) owns it. Historical [#341](https://github.com/cslib-community/cslib-frontier/pull/341) is not present-day coverage: [#375](https://github.com/cslib-community/cslib-frontier/pull/375) withdrew overclaimed results. The draft's `AlgP/poly` and arithmetic field/constant conventions need reconciliation with circuit-based `VP`. |
| 16.23 (ZEROP in P implies lower bounds) | Theorem | 294 / 310 | **Endpoint not located.** Arithmetic PIT and polynomial evaluation infrastructure do not establish the disjunction $\mathrm{NEXP}\nsubseteq\mathrm{P/poly}$ or permanent lower bounds. Owned by [#891 M4](https://github.com/cslib-community/cslib-frontier/issues/891); fix the formal PIT input/field and formula-versus-circuit convention first. |
| 16.24 (EXP in P/poly implies EXP = MA) | Lemma | 294 / 310 | **Endpoint not located.** No such implication was found in the MA, EXP, nonuniform-class or derandomization sources. A prerequisite of the [#891](https://github.com/cslib-community/cslib-frontier/issues/891) proof route; the native MA class and existence of interactive protocols alone do not prove it. |
| 16.25 (PIT plus small permanent gives $\mathrm{P}^{\rm perm}\subseteq\mathrm{NP}$) | Lemma | 294 / 310 | **Endpoint not located.** No oracle-class inclusion with both hypotheses was located. Exact integer permanent output encoding and arithmetic constants matter. This is part of [#891](https://github.com/cslib-community/cslib-frontier/issues/891), not merely permanent membership in VNP. |
| 16.26 (NEXP in P/poly implies NEXP = EXP) | Lemma | 295 / 311 | **Endpoint not located.** Searches of NEXP, EXP, MA and nonuniform-class sources did not locate the easy-witness implication. It remains a prerequisite in [#891](https://github.com/cslib-community/cslib-frontier/issues/891)'s KI route. |
| 16.28 (matrix product improves expansion) | Lemma | 298 / 314 | **Source issue.** The printed bound is $\lambda(G'G)\le\lambda(G')\lambda(G')$, repeating $G'$; the intended operator-norm product uses $\lambda(G')\lambda(G)$. Taking $G$ to be the identity walk shows why the repeated factor is not valid in general. `Cslib.RotationMap.spectralExpansion_pow_le` in [Power](../CslibFrontier/Foundations/Combinatorics/Expander/Power.lean) handles repeated powers, not the literal erroneous two-graph statement. |
| 16.29 (tensor product preserves expansion) | Lemma | 299 / 315 | **Covered.** `Cslib.RotationMap.spectralExpansion_tensor_le` in [Tensor](../CslibFrontier/Foundations/Combinatorics/Expander/Tensor.lean) proves $\lambda(G\otimes H)\le\max\{\lambda(G),\lambda(H)\}$. Graphs are finite undirected labelled regular multigraphs represented by involutive rotation maps; the spectral parameter is the norm on mean-zero functions. No machine efficiency is asserted by this lemma. |
| 16.30 (replacement product expansion) | Lemma | 300 / 316 | **Partial.** `Cslib.RotationMap.spectralExpansion_balancedReplacement_le` in [Replacement](../CslibFrontier/Foundations/Combinatorics/Expander/Replacement.lean) gives $1-(1-\lambda(G))(1-\lambda(H))^2/24$, and `spectralExpansion_balancedReplacement_lt_one` gives a gap. This does not give the displayed $1-\epsilon\epsilon'/4$ estimate; product/normalization and constants must be compared, rather than identifying the two bounds. |
| 16.31 (strongly explicit expander family) | Theorem | 301 / 317 | **Partial.** `Cslib.RotationMap.spectralExpansion_affinePlaneTower_le` in [AffineTower](../CslibFrontier/Foundations/Combinatorics/Expander/AffineTower.lean) gives a concrete constant-degree tower. Its fixed-base rotation certificates do not prove uniform time polynomial in the bit length of a vertex name. The full strongly explicit endpoint was not located. |
| 16.32 (strongly explicit expanders at every size) | Theorem | 302 / 318 | **Partial.** `Cslib.RotationMap.zigzagTowerFamily` and `spectralExpansion_zigzagTowerFamily_le` in [TowerFamily](../CslibFrontier/Foundations/Combinatorics/Expander/TowerFamily.lean) give every vertex count with constant degree/gap. `polytime_arithmeticExpanderRotate` in [RotationMap/Family](../CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/RotationMap/Family.lean) charges unary size and vertex inputs and constructs tables; this is not the draft's polylogarithmic-time neighbour algorithm. |
| 16.34 (Reingold) | Theorem | 303 / 319 | **Covered.** `Cslib.Complexity.USTCON_mem_L` in [LogSpace/USTCON](../CslibFrontier/Computability/Complexity/Classes/LogSpace/USTCON.lean) proves undirected connectivity in native `L encUSTCON`. The library uses its explicit graph-instance encoding; the theorem is not parameterized by every imaginable graph encoding. The proof includes the reduction to its regular labelled graph model. |
| 16.35 (logarithmic expander diameter) | Theorem | 303 / 319 | **Covered, with a degree-free bound.** `Cslib.RotationMap.exists_walk_length_le_clog_of_spectralExpansion_lt` in [Connected](../CslibFrontier/Foundations/Combinatorics/Expander/Connected.lean): for a rotation map `G` with a nonempty label set `D` (a $\lvert D\rvert$-regular multigraph) and $\lambda(G)<1/4$, any two vertices are joined by a walk of at most $\lceil\log_4\lvert V\rvert\rceil$ steps in the simple graph `G.toSimpleGraph`. The bound does not depend on $d$, so it implies the draft's $O(d\log n)$. The proof is spectral, from the exact-length walks of `exists_neighbor_pow_eq`, not the draft's vertex-expansion count. [Checked client](../CslibFrontierTests/AroraBarakNearSteps.lean). |
| 16.39 (three statistical-distance facts) | Lemma | 306 / 322 | **Covered.** `Cslib.Probability.PMF.dist_eq` and `dist_map_le` in pinned [CSLib StatisticalDistance](https://github.com/leanprover/cslib/blob/ee99dd30bd1a9f466c25a51b39a5cb0bfe4d2342/Cslib/Probability/StatisticalDistance.lean) give half the $\ell^1$ distance and contraction. `dist_eq_sum_filter_lt` in [StatisticalDistance](../CslibFrontier/Probability/StatisticalDistance.lean), together with `abs_toOuterMeasure_toReal_sub_le_dist` in [Event](../CslibFrontier/Probability/StatisticalDistance/Event.lean), gives an attaining event and the event upper bound. Boolean tests are indicators of these events. These are finite-PMF statements, not complexity restrictions on tests. |
| 16.41 (min-entropy bounds collisions) | Lemma | 307 / 323 | **Covered.** `Cslib.Probability.PMF.collisionProbability_le_rpow_neg_minEntropy` in [MinEntropy](../CslibFrontier/Probability/MinEntropy.lean) proves the bound for arbitrary discrete PMFs. Binary logarithms are used. A lower bound $k$ on min-entropy gives the draft inequality by monotonicity of $2^{-k}$. |
| 16.42 (leftover hash lemma) | Lemma | 308 / 324 | **Covered.** `Cslib.Probability.IsUniversalHash.isStrongExtractor_of_entropy_div` and `isExtractor_append_of_entropy_div` in [Extractor/LeftoverHash](../CslibFrontier/Probability/Extractor/LeftoverHash.lean) derive the draft parameters from the general hashing theorem: collision bound $(1+δ)/2^k$, entropy $k/δ$, error $\sqrt{2δ}$ for every $δ>0$ and all lengths including $k=0$. The concatenated output is digest followed by seed; no efficiency or short-seed assertion. |
| 16.43 (full-length extractor from walks) | Lemma | 308 / 324 | **Partial.** [Extractor/Basic](../CslibFrontier/Probability/Extractor/Basic.lean) defines `Cslib.Probability.IsExtractor`; expansion and mixing machinery exists. No construction theorem with output length $n$ and seed $O(n-k+\log(1/\epsilon))$ was located. [#895](https://github.com/cslib-community/cslib-frontier/issues/895) is the existing extractor track. This is the chapter's walk construction, not an assertion that every existential extractor bound has been formalized. |
| 16.45 (Trevisan/NW extractor analysis) | Lemma | 310 / 326 | **Partial.** NW black-box reconstruction and code/list-decoding APIs exist, but no `ExtNW` theorem with entropy $m^3$, error $2\epsilon$ and $\epsilon>2^{-m^2}$ was found. The bad-source counting argument is not separately formalized as an extractor proof. Existing track: [#895](https://github.com/cslib-community/cslib-frontier/issues/895). |
| 16.46 (explicit extractor parameters) | Theorem | 311 / 327 | **Endpoint not located.** No native polynomial-time extractor with $k=N^{\Omega(1)}$, output $k^{1/3}$ and $O(\log N)$ seed was located. Universal matrix hashing has a different seed bound. Existing track: [#895](https://github.com/cslib-community/cslib-frontier/issues/895). |
| 16.47 (simulation from a weak source) | Theorem | 312 / 328 | **Endpoint not located.** No seed-enumeration simulator with runtime $2^t(T_A+T_E)$ and success at least $3/4$ from one $(N,k+2)$-source sample was found. The preceding discussion's $3/4$ success assumption on $A$ and majority convention are required, although the theorem box omits the former. Existing track: [#895](https://github.com/cslib-community/cslib-frontier/issues/895). |
| 16.48 (Nisan) | Theorem | 313 / 329 | **Partial.** `Cslib.Crypto.PRG.Nisan.secure_bitGenerator_of_le` and `card_bitSeed` in [Nisan/Bits](../CslibFrontier/Crypto/Primitives/PRG/Nisan/Bits.lean) prove finite read-once branching-program security with $O(\log(wR/\epsilon)\log R)$ seed bits. Native polynomial-time generator realization and a machine/configuration bridge yielding the stated simulation were not located. In particular the adjacent $\mathrm{BPL}\subseteq\mathrm{DSPACE}(\log^2 n)$ consequence is not supplied by this finite security theorem. [#459](https://github.com/cslib-community/cslib-frontier/issues/459) owns the machine endpoint; [#3187](https://github.com/cslib-community/cslib-frontier/issues/3187)/[#3216](https://github.com/cslib-community/cslib-frontier/pull/3216) completed the branching-program milestone. 2026-11-29 update (`979cf21b13`): the space-bounded derandomization consequences are now also proved in native visited-cell space by `Cslib.Complexity.BPL_subset_DSPACE_log2_sq` in [LogSpace/Randomized/NisanSpace.lean](../CslibFrontier/Computability/Complexity/Classes/LogSpace/Randomized/NisanSpace.lean) (`BPL ⊆ DSPACE(log² n)`) and Saks–Zhou `Cslib.Complexity.BPL_subset_DSPACE_log2_mul_sqrt` in [LogSpace/Randomized/SaksZhou/DecisionSpace.lean](../CslibFrontier/Computability/Complexity/Classes/LogSpace/Randomized/SaksZhou/DecisionSpace.lean) (`BPL ⊆ DSPACE(log^{3/2} n)`). |
| 16.49 (recycling lemma) | Lemma | 314 / 330 | **Partial.** `Cslib.Probability.IsTwoUniversal.leftover_hash_conditional_of_isSource` in [MinEntropy/LeftoverHash](../CslibFrontier/Probability/MinEntropy/LeftoverHash.lean) handles hashing when every conditional source has an entropy guarantee. The draft allows any extractor and discards rare heavy side-information fibers; that endpoint with $k=n-(s+1)-\log(1/\epsilon)$ was not located. Existing extractor track: [#895](https://github.com/cslib-community/cslib-frontier/issues/895). |
| 16.52 (recursive generator error) | Theorem | 315 / 331 | **Partial.** `Cslib.Crypto.PRG.Nisan.abs_dens_foldlIdx_blocks_sub_le` in [Nisan](../CslibFrontier/Crypto/Primitives/PRG/Nisan.lean) gives error $(2^k-1)w/(2\sqrt{\lvert X\rvert})$ for the hashing generator. It is not the draft's extractor-recursive $3^k\epsilon$ theorem. Definition 16.51 also needs an indexing repair: its displayed output length is $2^k$ but its $k=1$ case outputs one bit. Existing tracks: [#895](https://github.com/cslib-community/cslib-frontier/issues/895), [#459](https://github.com/cslib-community/cslib-frontier/issues/459). |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 16.2, Definition 16.2 (pseudorandom distributions and S(ℓ)-PRGs) | Definition | 283 / 299 | **Covered.** `Cslib.Crypto.PRG.IsCircuitTest` in [PRG/Circuit.lean](../CslibFrontier/Crypto/Primitives/PRG/Circuit.lean) and `Cslib.Complexity.ExponentialTimePRG` / `Cslib.Complexity.CanonicalDerandomizer` in [CanonicalDerandomizer.lean](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization/CanonicalDerandomizer.lean). |
| 16.7, Definition 16.7 (worst-case hardness H_wrs) | Definition | 286 / 302 | **Covered.** Nonuniform circuit-complexity lower bounds (`Cslib.Circuits.Boolean.SIZE` in [PPoly.lean](../CslibFrontier/Computability/Circuit/Boolean/PPoly.lean) and [WorstCaseHardness.lean](../CslibFrontier/Computability/Complexity/Classes/BPP/WorstCaseHardness.lean)). |
| 16.16, Definition 16.16 (Nisan–Wigderson generator) | Definition | 290 / 306 | **Covered.** `Cslib.Crypto.PRG.NisanWigderson.generator` in [NisanWigderson.lean](../CslibFrontier/Crypto/Primitives/PRG/NisanWigderson.lean). |
| 16.17, Definition 16.17 (combinatorial designs) | Definition | 291 / 307 | **Covered.** `Cslib.Crypto.PRG.NisanWigderson.Design` in [NisanWigderson.lean](../CslibFrontier/Crypto/Primitives/PRG/NisanWigderson.lean) and `Cslib.IsDesign` in [Design/ReedSolomon.lean](../CslibFrontier/Foundations/Combinatorics/Design/ReedSolomon.lean). |
| 16.36, Definition 16.36 (min-entropy H_∞) | Definition | 305 / 321 | **Covered.** `Cslib.Probability.PMF.minEntropy` and `Cslib.Probability.PMF.IsSource` in [MinEntropy.lean](../CslibFrontier/Probability/MinEntropy.lean). |
| 16.38, Definition 16.38 (statistical distance) | Definition | 306 / 322 | **Covered.** `Cslib.Probability.PMF.StatisticallyClose` and `PMF.dist` in pinned CSLib (`Cslib/Probability/StatisticalDistance.lean`). |
| 16.40, Definition 16.40 ((k, ε)-extractor) | Definition | 307 / 323 | **Covered.** `Cslib.Probability.IsExtractor` and `Cslib.Probability.IsStrongExtractor` in [Extractor/Basic.lean](../CslibFrontier/Probability/Extractor/Basic.lean). |
| 16.44, Definition 16.44 (list-decodable error-correcting code) | Definition | 309 / 325 | **Covered.** `Cslib.Code.IsListDecodable` and `Cslib.ListCode.ListDecodes` in [Code/ListDecoding.lean](../CslibFrontier/Foundations/Data/Code/ListDecoding.lean). |
| 16.51, Definition 16.51 (Nisan's space-bounded generator) | Definition | 315 / 331 | **Covered.** `Cslib.Crypto.PRG.Nisan.generator` in [PRG/Nisan.lean](../CslibFrontier/Crypto/Primitives/PRG/Nisan.lean) and `Cslib.Crypto.PRG.Nisan.bitGenerator` in [PRG/Nisan/Bits.lean](../CslibFrontier/Crypto/Primitives/PRG/Nisan/Bits.lean). |


### What the existing API establishes

- **Exponential hardness:** [BPP/Derandomization](../CslibFrontier/Computability/Complexity/Classes/BPP/Derandomization.lean)
  proves the uniform `P = BPP` consequence of eventual exponential average-case hardness in `E`.
  This does not cover all monotone hardness functions $S$ or arbitrary supplied PRGs.
- **Finite pseudorandomness:** NW reconstruction has explicit gate overhead; Nisan security
  concerns read-once programs. The latter's seeds are a finite product type of the stated
  cardinality, not yet a native encoded generator evaluation theorem.
- **Expanders:** spectral products, a concrete tower and every-size families are available.
  Unary-size table construction and a strongly explicit neighbour algorithm are different claims.
- **Extractors:** seeded/strong extractor definitions and universal-hashing constructions are
  available. The Trevisan, weak-source simulation and arbitrary-extractor recycling endpoints
  remain with the existing extractor track. Neither PIT correctness nor the arithmetic
  lower-bound developments complete the KI disjunction.

## Chapter 17: hardness amplification and error-correcting codes

Snapshot and model conventions: the same main and dependency revisions as Chapter 16 above.
All **13 numbered result headings** were checked in the PDF text across pages 337–364,
including 17.26–17.28 and the final 17.31 after the earlier headline hardness results. Inspection covers the hard-core,
XOR, worst-case encoding/schedule, code, Sudan interpolation and local decoding modules.
General finite coding bounds, probabilistic oracle-query decoding, native encoding runtime and
uniform language-family hardness are distinguished. The searches and no-build limitations above
apply; a missing packaged corollary is not a claim that its finite mathematics is unavailable.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 17.2 (Yao XOR lemma) | Theorem | 322 / 338 | **Partial.** `Cslib.Circuits.Boolean.card_eq_xorPower_div_le` in [XorLemma](../CslibFrontier/Computability/Circuit/Boolean/XorLemma.lean) proves agreement at most $1/2+\eta+(1/2-\eta)(1-\delta)^k$, from hardness against size $T(s+3)+2+2T(T+2)$ with $1\le3\eta^2\delta^2T$. This is a genuine nonuniform XOR lemma; it does not give the draft's sharp retained size $\epsilon^2 S/(100\log(1/(\delta\epsilon)))$ under $\epsilon>2(1-\delta/2)^k$. |
| 17.5 (Impagliazzo hard-core lemma) | Lemma | 323 / 339 | **Partial.** `Cslib.Circuits.Boolean.exists_isHardCoreMeasure_of_le` in [HardCore](../CslibFrontier/Computability/Circuit/Boolean/HardCore.lean) gives a $[0,1]$-weighted hard core of density at least $\delta$, size $(S-(2+2T(T+2)))/T$ and advantage $\epsilon$, for $1\le3\epsilon^2\delta^2T$. Normalizing its positive mass gives a distribution. The draft's logarithmic size-loss estimate is not supplied. Its printed $f:\{0,1\}^n\to\{0,1\}^n$ is a type typo in a Boolean-prediction statement. [#3557](https://github.com/cslib-community/cslib-frontier/issues/3557) and [#3567](https://github.com/cslib-community/cslib-frontier/pull/3567) concern set rounding, not that sharp parameter target. |
| 17.9 (existence of constant-rate codes) | Lemma | 329 / 345 | **Covered, with a linear code.** `Cslib.Code.exists_linearMap_two_mul` in [Varshamov](../CslibFrontier/Foundations/Data/Code/Varshamov.lean): for $0\le\delta<1/2$ and every $n$, there is an injective linear $E:\mathbb F_2^n\to\mathbb F_2^m$ with $m=\lfloor2n/(1-H(\delta))\rfloor$ whose distinct codewords differ in at least $\delta m$ positions. Here $H(\delta)=$ `Real.binEntropy δ / Real.log 2`, the entropy in bits. It holds for every $n$, not only large $n$. The proof uses a random parity-check matrix (Varshamov's union bound, `exists_mulVec_ne_zero_of_card_lt`) and the ball-volume bound `card_filter_hammingDist_le_le_exp_mul_qaryEntropy`, not the draft's random codewords. [#4666](https://github.com/cslib-community/cslib-frontier/issues/4666) owns linear codes beyond this bound. [Checked client](../CslibFrontierTests/AroraBarakNearSteps.lean). |
| 17.14 (local decoding implies hardness amplification) | Theorem | 332 / 348 | **Source issue.** The displayed conclusion is $H_{\rm wrs}(g)(n)\ge S(\epsilon n)^\epsilon$, whereas the section and Figure 17.2 describe average-case hardness. Thus the box does not state its intended amplification endpoint. [WorstCase](../CslibFrontier/Computability/Circuit/Boolean/HardnessAmplification/WorstCase.lean), `Cslib.Circuits.Boolean.complexity_le_of_agree_hardnessEncode`, supplies reconstruction for a particular Reed–Muller/Hadamard encoding, not a generic theorem from an arbitrary locally decodable ECC. [#2929](https://github.com/cslib-community/cslib-frontier/issues/2929) owns query-bounded LDC infrastructure, not automatically this uniform class bridge. |
| 17.15 (Walsh–Hadamard distance) | Lemma | 332 / 348 | **Covered.** `Cslib.BitString.two_mul_hammingDist_hadamardCode` and `hadamardCode_injective` in [Hadamard](../CslibFrontier/Foundations/Data/Code/Hadamard.lean) prove injectivity and exact distance half the block length for distinct messages. `minDist_range_hadamardCode` assumes a nonempty message-coordinate type; at zero message bits there is only one message, so pairwise separation is vacuous. No efficient decoding claim is needed for this result. |
| 17.18 (Reed–Solomon distance) | Lemma | 334 / 350 | **Covered.** `Cslib.Code.le_minDist_reedSolomon` and `minDist_reedSolomon` in [ReedSolomon](../CslibFrontier/Foundations/Data/Code/ReedSolomon.lean) give distance $m-n+1$ for degree $<n$ evaluated at $m$ distinct points, with $1\le n\le m$ for equality. This implies the draft's weaker relative separation $1-n/m$. The source definition uses “at least” separation; this is not an equality to the weaker bound. |
| 17.20 (concatenation distance) | Lemma | 335 / 351 | **Covered.** `Cslib.Code.mul_hammingDist_le_hammingDist_concat` and `le_minDist_image_concat` in [Concatenation](../CslibFrontier/Foundations/Data/Code/Concatenation.lean) give the product lower bound for any inner/outer codes. Specializing to RS and Hadamard, using a fixed binary representation of field symbols, yields the draft bound. Distances are absolute natural numbers before normalization; no encoding/decoding runtime is part of this claim. |
| 17.24 (worst-case to mild hardness) | Theorem | 340 / 356 | **Partial.** `Cslib.Circuits.Boolean.complexity_le_pow_of_agree_hardnessEncode` in [WorstCase](../CslibFrontier/Computability/Circuit/Boolean/HardnessAmplification/WorstCase.lean) gives explicit finite reconstruction. `Cslib.HardnessEncoding.encodedLanguage_mem_E` in [PolyTime](../CslibFrontier/Computability/Complexity/HardnessEncoding/PolyTime.lean) supplies uniform `E` membership; `eventually_isAverageCaseHard_encodedSlice` in [Schedule](../CslibFrontier/Computability/Circuit/Boolean/HardnessAmplification/Schedule.lean) treats exponential worst-case hardness. No all-functions-$S$ family theorem with retained hardness $S(n/c)/n^c$ and $0.99$ agreement was located. |
| 17.25 (worst-case hardness gives PRGs) | Theorem | 341 / 357 | **Partial.** `Cslib.Complexity.P_eq_BPP_of_eventually_two_pow_le_complexity` in [BPP/WorstCaseHardness](../CslibFrontier/Computability/Complexity/Classes/BPP/WorstCaseHardness.lean) proves `P = BPP` from eventual exponential worst-case circuit hardness of a language in `E encBits`. It does not state an $S(\sqrt\ell)^\epsilon$-PRG theorem for general $S$. A generalization must state regularity, growth and rounding assumptions on $S$ instead of inheriting the box's unrestricted $S:\mathbb N\to\mathbb N$. |
| 17.26 (Johnson bound) | Theorem | 342 / 358 | **Covered.** `Cslib.Code.card_filter_hammingDist_le_mul_two_mul_sq_lt_one` in [BinaryJohnson](../CslibFrontier/Foundations/Data/Code/BinaryJohnson.lean) gives list size strictly below $1/(2\delta^2)$ for distance at least $1/2-\delta^2$ and radius $1/2-\delta$, with $\delta>0$ and nonempty positions. For draft distance $1/2-\epsilon$ and $\delta\ge\sqrt\epsilon$, this applies by weakening separation. The vectors counted must be distinct **codewords**, as the surrounding text specifies, not arbitrary vectors near the received word; division by zero at $\delta=0$ is excluded. |
| 17.27 (Sudan interpolation) | Lemma | 343 / 359 | **Partial.** `Cslib.Code.Sudan.exists_isInterpolant` and `isInterpolant_interpolant` in [SudanInterpolant](../CslibFrontier/Foundations/Data/Code/SudanInterpolant.lean) supply nonzero interpolants under an explicit monomial-count condition, with weighted degree. The rectangular bidegree $\lceil\sqrt m\rceil+1$ corollary and a native polynomial-time construction certificate for that exact input representation were not located. Polynomial expressions and an executable linear-algebra definition alone do not certify the boxed runtime. |
| 17.28 (agreement implies polynomial factor) | Lemma | 343 / 359 | **Covered.** `Cslib.Code.Sudan.IsInterpolant.eval_eq_zero` and `IsInterpolant.X_sub_C_dvd` in [SudanInterpolant](../CslibFrontier/Foundations/Data/Code/SudanInterpolant.lean) prove the root-count/divisibility argument when substituted degree is below the number of agreeing distinct abscissae. Its weighted-degree API uses $D$ in place of $(d+1)(\lceil\sqrt m\rceil+1)$. For the draft bidegree bound $r$, substitution has degree at most $(d+1)r$. The input is a set of pairs: agreeing distinct pairs have distinct abscissae. Repeated data records would require deduplication, rather than counting multiplicity as additional roots. |
| 17.31 (worst-case to strong average-case hardness) | Theorem | 346 / 362 | **Partial.** `Cslib.HardnessEncoding.eventually_isAverageCaseHard_encodedSlice` in [Schedule](../CslibFrontier/Computability/Circuit/Boolean/HardnessAmplification/Schedule.lean), together with `encodedLanguage_mem_E` in [PolyTime](../CslibFrontier/Computability/Complexity/HardnessEncoding/PolyTime.lean), proves eventual exponential average-case hardness in `E` from eventual exponential worst-case hardness. This is the strong-hardness special case, not a theorem for arbitrary $S$ with retained hardness $S(n/c)^{1/c}$. The draft proof's footnote assumes growth/computability of $S$ and sketches removing them; no corresponding general schedule/guessing construction was located. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 17.1, Definition 17.1 (average-case hardness H_avg^ρ) | Definition | 321 / 337 | **Partial.** Two-parameter `(S, ρ)` average-case hardness is specialized to the linked `ε = 1/s` predicate: `Cslib.Circuits.Boolean.IsAverageCaseHard` in [HardnessAmplification.lean](../CslibFrontier/Computability/Circuit/Boolean/HardnessAmplification.lean). |
| 17.3, Definition 17.3 (δ-density distribution) | Definition | 323 / 339 | **Covered.** `Cslib.Circuits.Boolean.IsHardCoreMeasure` in [HardCore.lean](../CslibFrontier/Computability/Circuit/Boolean/HardCore.lean) and `Cslib.Circuits.Boolean.IsHardCoreSet` in [HardCore/Set.lean](../CslibFrontier/Computability/Circuit/Boolean/HardCore/Set.lean). |
| 17.8, Definition 17.8 (binary error-correcting codes and fractional Hamming distance) | Definition | 328 / 344 | **Covered.** `Cslib.Code.minDist` in [Code/Basic.lean](../CslibFrontier/Foundations/Data/Code/Basic.lean) together with Mathlib `hammingDist`. |
| 17.12, Definition 17.12 (local decoder) | Definition | 330 / 346 | **Covered.** `Cslib.Code.LocalDecoder` in [LocallyDecodable/Basic.lean](../CslibFrontier/Computability/LocallyDecodable/Basic.lean). |
| 17.16, Definition 17.16 (error-correcting codes over general alphabet Σ) | Definition | 333 / 349 | **Covered.** `Cslib.Code.minDist` in [Code/Basic.lean](../CslibFrontier/Foundations/Data/Code/Basic.lean) is polymorphic over any finite alphabet with `DecidableEq`. |
| 17.17, Definition 17.17 (Reed–Solomon code) | Definition | 334 / 350 | **Covered.** `Cslib.Code.reedSolomon` in [Code/ReedSolomon.lean](../CslibFrontier/Foundations/Data/Code/ReedSolomon.lean). |
| 17.19, Definition 17.19 (concatenated RS ∘ WH code) | Definition | 334 / 350 | **Covered.** `Cslib.Code.concat` in [Code/Concatenation.lean](../CslibFrontier/Foundations/Data/Code/Concatenation.lean) with `Cslib.Code.reedSolomon` ([Code/ReedSolomon.lean](../CslibFrontier/Foundations/Data/Code/ReedSolomon.lean)) and `Cslib.BitString.hadamardCode` ([Code/Hadamard.lean](../CslibFrontier/Foundations/Data/Code/Hadamard.lean)). |
| 17.22, Definition 17.22 (Reed–Muller codes) | Definition | 335 / 351 | **Covered.** `Cslib.Code.reedMuller` in [Code/ReedMuller.lean](../CslibFrontier/Foundations/Data/Code/ReedMuller.lean). |
| 17.29, Definition 17.29 (local list decoder) | Definition | 344 / 360 | **Partial.** `Cslib.Code.lineListDecode` in [Code/LocalListDecoding.lean](../CslibFrontier/Foundations/Data/Code/LocalListDecoding.lean) and `Cslib.Crypto.GoldreichLevin.wordListDecode` in [WordListDecoder.lean](../CslibFrontier/Crypto/Computational/GoldreichLevin/WordListDecoder.lean) give concrete local list decoders; a single generic oracle-machine `LocalListDecoder` structure is not separately defined. |


### What the existing API establishes

- **Hardness amplification:** there are actual quantitative XOR and hard-core theorems. Their
  polynomial loss in $1/\delta$ is not the logarithmic loss in the draft. The hard-core
  distribution formulation should also not be confused with the separate hard-core set theorem.
- **Coding:** Hadamard distance, RS distance, concatenation, finite Gilbert and Johnson bounds,
  and Sudan interpolation/root containment are present. Counting lemmas do not by themselves
  certify the runtime of the corresponding decoder or a native local-query implementation.
- **Uniform hardness:** the explicit Reed–Muller/Hadamard encoding and its exponential-hardness
  schedule give `P = BPP` from eventual exponential worst-case hardness. The general-$S$
  17.24/17.25 endpoints remain separate. These results do not establish infinitely-often
  hardness variants or all resource tradeoffs in the book.

## Chapter 18: PCP and hardness of approximation

Snapshot: `b91d5151fd7dc665a5e3efcb466077caf44e690d` on 2026-11-12, CSLib pin
`ee99dd30bd1a9f466c25a51b39a5cb0bfe4d2342`. All 24 numbered result headings were
checked against PDF pp. 367–400, including the technical notes after the exercises.
Searches inspected `Computability/PCP`, `Classes/PCP`, Boolean analysis, constraint graphs
and the approximation modules on that snapshot. “Endpoint not located” means not located in
those sources or by repository-wide searches for the named constructions, not semantic absence
from all possible general lemmas. This is source inspection, without new Lean elaboration or
an axiom audit. The library's polynomial-time certificates use native multitape TMs and explicit
embeddings into `List Bool`; their validity does not depend on identifying an uncosted finite
construction with a polynomial-time reduction. In the table, library `unsatVal` is $1-\mathrm{val}$.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 18.2 (PCP theorem) | Theorem | 353 / 369 | **Covered.** `Cslib.Complexity.NP_eq_PCP_log` in [Completeness.lean](../CslibFrontier/Computability/PCP/Completeness.lean) gives equality for every input encoding, with randomness bounded by a constant times `Nat.log 2 n + 1`, constantly many nonadaptive Boolean queries, perfect completeness and soundness $1/2$. The additive one handles short inputs. NP is the deterministic-verifier class; efficiency is certified in the native TM model. |
| 18.4 (scaled-up PCP) | Theorem | 354 / 370 | **Endpoint not located.** No equality of polynomial-randomness constant-query PCP with NEXP was found in the PCP classes or completeness modules. [#892](https://github.com/cslib-community/cslib-frontier/issues/892) owns the related BFL/MIP = NEXP objective, not an already proved PCP bridge. The scaled PCP characterization needs its own explicit transfer. Open [#3609](https://github.com/cslib-community/cslib-frontier/pull/3609) supplies an oracularization direction in a proposed `PCPPoly` model, not this equality; its description explicitly leaves NEXP inclusion open. |
| 18.7 (MAX-3SAT approximation consequence) | Theorem | 355 / 371 | **Covered.** `Cslib.Complexity.P_eq_NP_of_maxThreeSAT_approx` in [MaxThreeSAT/Approx.lean](../CslibFrontier/Computability/PCP/Approximation/MaxThreeSAT/Approx.lean): every $\rho>1-1/(3\cdot2^{77})$ is a constant of the corollary. A polynomial-time algorithm on `encCNF` that outputs, for every formula with at most three literals per clause (the draft's 3CNF, §2.3.1), the variables of an assignment satisfying at least $\rho\cdot\mathrm{val}(\varphi)\,m$ clauses (Definition 18.5) gives `P enc = NP enc` for every instance encoding. The extraction step `GapThreeSAT_mem_PromiseP_of_approx` separates `GapThreeSAT s` for every $0\le s<\rho$ by comparing the satisfied count with a rational between $s$ and $\rho$. The constant comes from `GapThreeSAT_npHard` (Dinur's route, not the draft's PCP verifier). [Checked client](../CslibFrontierTests/AroraBarakNearSteps.lean), including the source's $\exists\rho<1$ form. |
| 18.8 (gap-producing 3SAT reduction) | Theorem | 356 / 372 | **Covered.** `Cslib.Complexity.GapThreeSAT_npHard`, using `exists_linear_clause_reduction_GapTwoCSP_GapThreeSAT` in [MaxThreeSAT.lean](../CslibFrontier/Computability/PCP/Approximation/MaxThreeSAT.lean), provides an encoded polynomial-time gap reduction with perfect completeness. The formal no-bound is $\mathrm{val}\le s$; choosing $s<\rho<1$ gives the draft's strict $<\rho$ convention. |
| 18.13 (gap-CSP formulation) | Theorem | 358 / 374 | **Partial.** `Cslib.Complexity.GapTwoCSP_npHard` in [MaxCSP.lean](../CslibFrontier/Computability/PCP/Approximation/MaxCSP.lean) proves a constant gap over a 128-symbol alphabet, with full binary constraint tables and explicit encodings. This is not literally the draft's binary-alphabet bounded-arity CSP. [Completeness.lean](../CslibFrontier/Computability/PCP/Completeness.lean) and [Encoded/Verifier/Reduction.lean](../CslibFrontier/Computability/PCP/Encoded/Verifier/Reduction.lean) implement the reduction-to-verifier direction; no packaged equivalence for arbitrary draft-style binary qCSP instances was identified. |
| 18.15 (18.8 restated) | Lemma | 359 / 375 | **Covered.** `Cslib.Complexity.GapThreeSAT_npHard` in [MaxThreeSAT.lean](../CslibFrontier/Computability/PCP/Approximation/MaxThreeSAT.lean), with clauses of at most three literals and the explicit constant above. This counts the source's separately numbered restatement once. |
| 18.16 (3CNF to independent-set value) | Lemma | 359 / 375 | **Covered.** `Cslib.Complexity.SAT.exists_computableInPolyTime_indepNum_eq` in [AssignmentGraph.lean](../CslibFrontier/Computability/PCP/Approximation/AssignmentGraph.lean): a polynomial-time map `f : CNF ℕ → Graph` (on `encCNF`/`encGraph`) such that for every formula with at most three literals per clause, $\alpha(f(\varphi))=\mathrm{val}(\varphi)\,n/7$, with $n$ the distinct declared vertices and $\mathrm{val}=1-$`unsatVal`. The same theorem states the draft's size, $n=7m$ for $m$ clauses when some clause is nonempty, so the contract fixes $\alpha=\mathrm{val}(\varphi)\,m$ and is not met by a trivial graph. The map is the draft's graph (`assignmentGraph`): seven vertices per clause labelled by consistent satisfying assignments to the clause's variables, cliques on clusters, edges between inconsistent labels. Clauses with fewer than three distinct variables repeat labels, as the draft says. **Degenerate cases outside the draft's proof:** an empty clause's seven vertices are adjacent to all others, and a formula whose clauses are all empty (or with no clauses) maps to the empty graph, which the statement then forces. [Checked client](../CslibFrontierTests/AssignmentGraph.lean). |
| 18.19 (walk stays in a set) | Lemma | 361 / 377 | **Source issue.** The displayed bounds have exponent $k$ although the walk is parameterized by $\ell$, and $k$ is unbound. Moreover $(\beta-2\lambda)^k$ is not a valid universal lower bound for negative base and even exponent without further restrictions. A corrected exponent and lower-bound range must be fixed before comparing to expander-walk APIs. |
| 18.20 (independent-set amplification) | Lemma | 362 / 378 | **Endpoint not located.** The expander-walk graph transformation with fractional independence number between $(\widetilde\alpha(G)\pm2\lambda)^{\log n}$ and polynomial output size was not found. [IndependentSet.lean](../CslibFrontier/Computability/PCP/Approximation/IndependentSet.lean) proves every-constant $0 < s < 1$ gap hardness (`GapIndependentSet_npHard`, `GapClique_npHard`) via FGLSS and independent verifier repetition (`PCPWith_one`), rather than Lemma 18.20's graph-level expander amplification or the §18.3 $n^{-\delta}$ subconstant gap. |
| 18.21 (Walsh–Hadamard PCP) | Theorem | 363 / 379 | **Covered.** Endpoint, different proof route: `Cslib.Complexity.NP_subset_PCP_log` in [Completeness.lean](../CslibFrontier/Computability/PCP/Completeness.lean) gives the stronger logarithmic-randomness result, hence a polynomial randomness allowance. The proof uses encoded Dinur amplification and a Hadamard assignment tester, rather than a separately packaged exponential Walsh–Hadamard verifier for QUADEQ. The NP-completeness of QUADEQ that this proof starts from is `Cslib.Complexity.QUADEQ_npComplete` in [QUADEQ.lean](../CslibFrontier/Computability/Complexity/Problems/QUADEQ.lean) (Exercise 2§18). |
| 18.23 (linearity testing) | Theorem | 364 / 380 | **Covered.** `Cslib.BitString.exists_hammingDist_parityOn_le_of_le_blrAcceptance` in [Linearity.lean](../CslibFrontier/Foundations/BooleanAnalysis/Linearity.lean), with $\epsilon=1-\rho$, gives agreement at least $\rho$ with a parity. Uniform finite cube `ι → Bool`, coordinatewise XOR addition and normalized Hamming distance match the draft's GF(2) model; there is no machine-time claim. |
| 18.25 (exponential PCP of proximity) | Theorem | 368 / 384 | **Partial.** [AssignmentTester.lean](../CslibFrontier/Computability/PCP/AssignmentTester.lean), notably `Cslib.PCP.HadamardTester.exists_inputDist_le_of_le_acceptProb`, tests long-code encodings of two labels against a binary constraint. It does not state the draft's arbitrary-circuit, Walsh–Hadamard-input proximity theorem with $0.99$ agreement and polynomial randomness. The related PCPP objective is already listed under [#2131](https://github.com/cslib-community/cslib-frontier/issues/2131). |
| 18.26 (two-piece PCP of proximity) | Theorem | 368–369 / 384–385 | **Partial.** The same [Hadamard assignment tester](../CslibFrontier/Computability/PCP/AssignmentTester.lean) supplies two-endpoint proximity machinery, but not the arbitrary split $n_1+n_2=n$, circuit input and quantitative guarantees of this corollary. This number is a proximity result, not an independent-set hardness theorem. |
| 18.28 (PCP main lemma) | Lemma | 369 / 385 | **Partial.** `Cslib.PCP.Encoded.Graph.min_le_unsatVal_amplify` in [Encoded/Amplification.lean](../CslibFrontier/Computability/PCP/Encoded/Amplification.lean) doubles the gap up to a threshold; its executable iteration and final native polynomial-time certificate are in [Encoded/Amplification/Iteration.lean](../CslibFrontier/Computability/PCP/Encoded/Amplification/Iteration.lean). The formal round uses fixed 128-symbol binary constraints, not binary-alphabet qCSP; the exact source constant-linear size contract is not the stated native runtime contract. The PCP endpoint itself is covered by 18.2. |
| 18.29 (gap amplification) | Lemma | 370 / 386 | **Partial.** `Cslib.PCP.ConstraintGraph.min_le_div_unsatVal_power_preprocessWith` in [Amplification/Family.lean](../CslibFrontier/Computability/PCP/Amplification/Family.lean), with the fixed parameters in [Amplification/Arithmetic.lean](../CslibFrontier/Computability/PCP/Amplification/Arithmetic.lean), implements amplification via preprocessing and killed walks. It is not the exact all-$\ell$ binary-qCSP CL-reduction statement. |
| 18.30 (alphabet reduction) | Lemma | 370 / 386 | **Partial.** `Cslib.PCP.ConstraintGraph.le_unsatVal_composeSelected` and `satisfiable_composeSelected_iff` in [SelectedComposition.lean](../CslibFrontier/Computability/PCP/SelectedComposition.lean) reduce to 128 symbols, with loss 840. The draft reduces to a binary alphabet, constant arity, with loss three. Its exact quantitative statement is not established by this different composition. |
| 18.31 (powering) | Lemma | 371 / 387 | **Partial.** `Cslib.PCP.RegularConstraintGraph.power`, `card_alphabet_power`, `satisfiable_power` in [Power.lean](../CslibFrontier/Computability/PCP/Power.lean) and `le_unsatVal_power` in [PoweringBound.lean](../CslibFrontier/Computability/PCP/PoweringBound.lean) prove killed-walk powering. The draft uses fixed-length lazy walks, a $\sqrt t$ gain, and different alphabet/constraint counts; those precise bounds are not the formal statement. |
| 18.32 (plurality event lower bound) | Lemma | 374 / 390 | **Partial; not separately formalized in this model.** `Cslib.PCP.RegularConstraintGraph.le_expect_numHits` in [PoweringBound.lean](../CslibFrontier/Computability/PCP/PoweringBound.lean) serves the corresponding first-moment role for killed walks. It does not prove the draft's per-edge/per-position $B_{j,f}$ bound for fixed-length lazy walks. |
| 18.33 (intersection bound) | Lemma | 375 / 391 | **Partial; not separately formalized in this model.** `Cslib.PCP.RegularConstraintGraph.expect_numHits_sq_le` in [PoweringBound.lean](../CslibFrontier/Computability/PCP/PoweringBound.lean) provides the second-moment estimate used by the formal proof. The draft's event indexing and $30kd\epsilon$ constant are not its statement; the displayed source intersection also repeats $j$ where the subsequent argument uses $j'$. |
| 18.34 (union from pairwise intersections) | Lemma | 376 / 392 | **Covered.** `Finset.sum_card_le_four_mul_card_biUnion` in [PairwiseIntersection](../CslibFrontier/Foundations/Combinatorics/SetFamily/PairwiseIntersection.lean): for finite sets `A : Fin n → Finset α` and a natural number $C>0$ with $\sum_{i<j}\lvert A_i\cap A_j\rvert\le C\sum_i\lvert A_i\rvert$, it proves $\sum_i\lvert A_i\rvert\le4C\lvert\bigcup_iA_i\rvert$, the claim with the denominator cleared. Boundary convention: the denominator $4C$ needs $C>0$, which the draft's proof also uses, so the hypothesis is stated. The proof double counts and applies Cauchy–Schwarz (in fact $2C+1$ suffices), instead of the draft's random sub-family. [PoweringBound.lean](../CslibFrontier/Computability/PCP/PoweringBound.lean) still proves its own probability bound for its proof. [Checked client](../CslibFrontierTests/AroraBarakNearSteps.lean). |
| 18.35 (CSP view of proximity) | Theorem | 377–378 / 393–394 | **Partial.** [AssignmentTester.lean](../CslibFrontier/Computability/PCP/AssignmentTester.lean) constructs local constraint tests and proves `satisfies_toConstraintGraph_honestProof` and `exists_inputDist_div_le_unsatFrac`. These are not the source's arbitrary-circuit exponential transformation with two separately Walsh–Hadamard-encoded input blocks. |
| 18.36 (arity reduction) | Lemma | 383 / 399 | **Partial.** [ThreeSAT.lean](../CslibFrontier/Computability/PCP/ThreeSAT.lean) and [Encoded/ThreeSAT.lean](../CslibFrontier/Computability/PCP/Encoded/ThreeSAT.lean) implement the clause/assignment consistency construction for 3SAT used by completeness. The generic all-qCSP transformation to alphabet $2^q$ with loss $q$ and the source's CL size bound was not located as a public endpoint. |
| 18.37 (degree reduction) | Lemma | 383–384 / 399–400 | **Partial.** `Cslib.PCP.ConstraintGraph.degreeReduce`, `le_unsatVal_degreeReduce` and `satisfiable_degreeReduce_iff` in [DegreeReduction.lean](../CslibFrontier/Computability/PCP/DegreeReduction.lean) provide the cloud construction and gap preservation given expander clouds. This is parameterized by the cloud degree/spectral bound, not the draft's precise $100Wd$ loss. Executable preprocessing is separately certified. |
| 18.38 (expanderization and loops) | Lemma | 384 / 400 | **Partial.** `Cslib.PCP.ConstraintGraph.preprocess`, `spectralExpansion_preprocess_le`, `le_unsatVal_preprocess` in [Preprocess.lean](../CslibFrontier/Computability/PCP/Preprocess.lean) give regular expansion and satisfiability preservation. The added loop degree is not one half of the final degree; killed-walk powering does not need that draft convention. No exact $4d$-regular, half-loop, $10d$-loss endpoint is claimed. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 18.1, Definition 18.1 ((r, q)-PCP verifier and PCP(r, q)) | Definition | 353 / 369 | **Covered.** `Cslib.Complexity.PCPVerifier`, `Cslib.Complexity.IsPCPVerifier`, and `Cslib.Complexity.PCP` in [Classes/PCP.lean](../CslibFrontier/Computability/Complexity/Classes/PCP.lean) (nonadaptive verifier model). |
| 18.5, Definition 18.5 (3CNF satisfaction value val(φ)) | Definition | 355 / 371 | **Covered.** `1 - CNF.unsatVal φ` via [CNF/UnsatVal.lean](../CslibFrontier/Logics/Propositional/CNF/UnsatVal.lean) and [MaxThreeSAT.lean](../CslibFrontier/Computability/PCP/Approximation/MaxThreeSAT.lean). |
| 18.9, Definition 18.9 (ρ-GAP 3SAT) | Definition | 356 / 372 | **Covered.** `Cslib.Complexity.GapThreeSAT` in [MaxThreeSAT.lean](../CslibFrontier/Computability/PCP/Approximation/MaxThreeSAT.lean). |
| 18.10, Definition 18.10 (NP-hardness of ρ-GAP 3SAT) | Definition | 357 / 373 | **Covered.** `Cslib.Complexity.PromiseProblem.NPHard` in [Promise/Reduction.lean](../CslibFrontier/Computability/Complexity/Classes/Promise/Reduction.lean) applied to `Cslib.Complexity.GapThreeSAT` in [MaxThreeSAT.lean](../CslibFrontier/Computability/PCP/Approximation/MaxThreeSAT.lean). |
| 18.11, Definition 18.11 (qCSP_W instances) | Definition | 357 / 373 | **Partial.** `Cslib.PCP.ConstraintGraph` in [ConstraintGraph.lean](../CslibFrontier/Computability/PCP/ConstraintGraph.lean) and `Cslib.Complexity.GapTwoCSP` in [MaxCSP.lean](../CslibFrontier/Computability/PCP/Approximation/MaxCSP.lean) formalize binary (`q = 2`) CSPs over finite alphabets; general arity `q` CSPs are not unified into one type. |
| 18.22, Definition 18.22 (ρ-close to a linear function) | Definition | 364 / 380 | **Covered.** Fractional agreement and BLR linearity testing in [PCP/AssignmentTester.lean](../CslibFrontier/Computability/PCP/AssignmentTester.lean) and [DerandomizedBLR.lean](../CslibFrontier/Foundations/BooleanAnalysis/DerandomizedBLR.lean). |
| 18.27, Definition 18.27 (complete linear-blowup CL-reduction) | Definition | 369 / 385 | **Partial.** Concrete binary-graph amplification functions exist without a generic `IsCLReduction` predicate: Dinur's gap amplification transformations `Cslib.PCP.Encoded.Graph.amplify` and `Cslib.PCP.Encoded.Graph.amplifyIter` in [Amplification.lean](../CslibFrontier/Computability/PCP/Encoded/Amplification.lean) and [Amplification/Iteration.lean](../CslibFrontier/Computability/PCP/Encoded/Amplification/Iteration.lean). |


### What the existing PCP API establishes

- The class-level PCP theorem and native polynomial-time gap reductions are implemented, not
  merely postulated finite constructions. The gap-CSP alphabet and encodings remain visible.
- [IndependentSet.lean](../CslibFrontier/Computability/PCP/Approximation/IndependentSet.lean)
  proves `Cslib.Complexity.GapIndependentSet_npHard` and `Cslib.Complexity.GapClique_npHard` for
  every constant $0 < s < 1$ via FGLSS and repetition (`PCPWith_one`), together with
  `GapIndependentSet_notMem_PromiseP` and `GapClique_notMem_PromiseP` under $P\ne NP$. Neither
  supplies the size-dependent $n^{-\delta}$ hardness claimed in the unnumbered §18.3 conclusion.
- The many partial Dinur rows reflect a different, successful proof of 18.2, not a missing PCP
  theorem. Reimplementing every fixed-walk auxiliary lemma is not necessary to use that endpoint.

## Chapter 19: more PCP theorems and the Fourier transform technique

Snapshot and pin are as in Chapter 18. All 12 numbered results were checked against PDF
pp. 401–416. Inspection covers parallel repetition, Label Cover, the Håstad test, Fourier/noise
analysis, bucket weights and Kushilevitz–Mansour learning. The conversion between signs and bits
is $(-1)^b$ (`Cslib.BitString.signVal`); set frequencies correspond to parity characters.
Finite probability identities do not by themselves certify a randomized oracle machine's runtime.
Existing issue/PR searches included open and closed Håstad, Label Cover, repetition and Fourier
learning work. [#886](https://github.com/cslib-community/cslib-frontier/issues/886) is still open,
but its original missing-repetition description is older than the merged results below.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 19.3 (parallel repetition) | Theorem | 387 / 403 | **Partial.** Strong finite-game theorem present: `Cslib.PCP.TwoProverGame.value_pow_le_of_value_le` in [ParallelRepetition.lean](../CslibFrontier/Computability/PCP/ParallelRepetition.lean) proves Holenstein's bound $(1-\epsilon^3/6000)^{k/\log_2(\lvert A\rvert\lvert B\rvert)}$ over arbitrary tuple strategies, not just product strategies. This gives exponential decay in the finite two-prover model. It is not a theorem stated for every PCP verifier in the draft's representation. Encoded small-soundness Label Cover is also present in [SmallSoundness.lean](../CslibFrontier/Computability/PCP/Approximation/LabelCover/SmallSoundness.lean), `Cslib.Complexity.exists_GapLabelCover_npHard`; see merged [#2875](https://github.com/cslib-community/cslib-frontier/pull/2875) and [#3225](https://github.com/cslib-community/cslib-frontier/pull/3225). |
| 19.5 (Håstad's three-bit PCP) | Theorem | 387 / 403 | **Partial.** `Cslib.PCP.Hastad.gapLabelCover_dichotomy_lt_one` in [Hastad.lean](../CslibFrontier/Computability/PCP/Approximation/Hastad.lean) proves completeness $1-\delta$ and soundness $1/2+4\epsilon$ for the analytic three-query test, and [Hastad/Hardness.lean](../CslibFrontier/Computability/PCP/Approximation/Hastad/Hardness.lean) now certifies the full polynomial-time MAX-E3LIN hardness reduction (`Cslib.Complexity.GapExactThreeLin_npHard`, `Cslib.Complexity.GapLin_npHard_of_lt`, `Cslib.Complexity.P_eq_NP_of_maxExactThreeLin_approx`). Packaging the same test as a uniform randomized PCP verifier object in the library's `PCP` machine interface remains separate. |
| 19.6 (MAX-3SAT $7/8+\epsilon$ hardness) | Theorem | 388 / 404 | **Covered (imperfect completeness).** `Cslib.Complexity.GapMaxExactThreeSAT_npHard` and `Cslib.Complexity.P_eq_NP_of_maxExactThreeSAT_approx` in [Hastad/Hardness.lean](../CslibFrontier/Computability/PCP/Approximation/Hastad/Hardness.lean) compose `GapExactThreeLin_npHard` with the certified four-clause XOR gadget `CSP.toCNFBounded 3 CSP.paritySem` in [ThreeXOR.lean](../CslibFrontier/Computability/PCP/Approximation/ThreeXOR.lean) to prove NP-hardness of `GapMaxExactThreeSAT (1 - δ) (7 / 8 + ε)` for every $0<\delta$, $0<\epsilon$ with $7/8+\epsilon<1-\delta$ and `P = NP` from any polynomial-time $\rho$-approximation with $\rho>7/8$ (factor $8/7-\epsilon$). This corollary uses imperfect completeness ($1-\delta<1$); Håstad Theorem 6.5 (perfect completeness on satisfiable E3-CNF formulas) remains open in [#886](https://github.com/cslib-community/cslib-frontier/issues/886). |
| 19.7 (Plancherel and Parseval) | Lemma | 389 / 405 | **Covered.** `Cslib.BitString.expect_mul_eq_sum_fourierCoeff_mul` in [Fourier.lean](../CslibFrontier/Foundations/BooleanAnalysis/Fourier.lean) is the real-function inner-product identity, specialized to $g=f$ for Parseval. Cube coordinates are bits read as signs and expectations are uniformly normalized, matching the source. |
| 19.9 (large linearity-test coefficient) | Theorem | 390–391 / 406–407 | **Covered.** Covered by the proof: [Linearity.lean](../CslibFrontier/Foundations/BooleanAnalysis/Linearity.lean), `Cslib.BitString.blrAcceptance_eq_sum_fourierCoeff_pow_three` and the maximum-coefficient argument inside `exists_hammingDist_parityOn_le_of_le_blrAcceptance`, prove a coefficient at least $2\epsilon$ when acceptance is at least $1/2+\epsilon$. The public conclusion is the equivalent normalized Hamming-distance bound, via `fourierCoeff_signVal`. |
| 19.12 (noisy cubic Fourier identity) | Lemma | 392 / 408 | **Covered.** By specialization: `Cslib.PCP.Hastad.linearCorr_eq_sum` and `linearProb_eq_add_linearCorr` in [LinearTest.lean](../CslibFrontier/Computability/PCP/Approximation/Hastad/LinearTest.lean), taking the projection to be identity and the two tables equal, give $\sum_S\widehat f(S)^3(1-2\rho)^{\lvert S\rvert}=2\Pr[\mathrm{accept}]-1$. This matches the source test for a noise probability in $[0,1]$; source signs are `signVal` of Boolean tables. |
| 19.13 (low-degree truncation) | Theorem | 393 / 409 | **Source issue.** The draft states an unweighted signed cubic sum at degrees at most $k=(2\rho)^{-1}\log(1/\epsilon)$: acceptance $\ge1/2+\delta$ implies $\sum_{|\alpha|\le k}\hat f_\alpha^3\ge2\delta-\epsilon$. This is false. For $f(x)=-1$ exactly on $\{000,111\}$, at $\rho=\epsilon=1/4$, we get $\delta=1/64$ and every $k\ge2$ gives $\sum_{|\alpha|\le k}\hat f_\alpha^3=-1/4<2\delta-\epsilon$ (details in exercise row 19 §2). The counterexample is formalized in [LinearTestLowDegree](../CslibFrontierTests/LinearTestLowDegree.lean) (`linearProb_nae`, `sum_lowDegree_cube_nae`, and a final example proving the negation of the printed statement for every $k\ge\ln(1/\epsilon)/(2\rho)$). **Corrected statement covered:** with the noise weights kept, `Cslib.PCP.Hastad.two_mul_sub_le_sum_lowDegree_cube_mul` in [LinearTest.lean](../CslibFrontier/Computability/PCP/Approximation/Hastad/LinearTest.lean) proves $\sum_{|\alpha|\le k}\hat f_\alpha^3(1-2\rho)^{|\alpha|}\ge2\delta-\epsilon$ for $\rho\in(0,1/2]$, $\epsilon>0$ and every integer $k\ge\ln(1/\epsilon)/(2\rho)$. `two_mul_sub_le_sum_lowDegree_abs_cube` gives the same bound for $\sum_{|\alpha|\le k}|\hat f_\alpha|^3$, which is what the later decoding argument uses. Lemma 19.12 in this form is `linearCorr_id_eq_sum`. |
| 19.15 (odd Fourier support of folded functions) | Lemma | 393–394 / 409–410 | **Covered.** `Cslib.BitString.IsOdd.fourierCoeff_of_even` in [LongCode.lean](../CslibFrontier/Foundations/BooleanAnalysis/LongCode.lean) kills all even-cardinality coefficients, including the empty set. Its `IsOdd` is exactly $F(-x)=-F(x)$ after converting bits to signs, the draft's folding condition. |
| 19.16 (projected two-table test identity) | Lemma | 394 / 410 | **Covered.** `Cslib.PCP.Hastad.linearCorr_eq_sum` and `linearProb_eq_add_linearCorr` in [LinearTest.lean](../CslibFrontier/Computability/PCP/Approximation/Hastad/LinearTest.lean) give the projected Fourier sum and acceptance relation. `Cslib.BitString.projectSet` retains target coordinates with odd preimage multiplicity, the source's $h_2(\alpha)$; [LongCode.lean](../CslibFrontier/Foundations/BooleanAnalysis/LongCode.lean) supplies its character pullback identity. The identity holds without folding; folding removes the empty term. |
| 19.17 (soundness transfer to Håstad verifier) | Theorem | 395–396 / 411–412 | **Partial.** `Cslib.PCP.Hastad.graphLinearCorr_sq_le` and `gapLabelCover_dichotomy_lt_one` in [Hastad.lean](../CslibFrontier/Computability/PCP/Approximation/Hastad.lean) prove finite Label Cover soundness via spectral decoding. Their cutoff-dependent bound differs from the explicit source condition $\rho\delta^2>\epsilon$; an encoded verifier and that exact quantitative implication are not supplied. |
| 19.18 (finding large Fourier coefficients in polynomial time) | Theorem | 397–398 / 413–414 | **Partial.** [KushilevitzMansour.lean](../CslibFrontier/MachineLearning/UniformLearning/KushilevitzMansour.lean), in namespace `Cslib.MachineLearning.UniformLearning`, has `inter_mem_bucketSearch`, `mul_card_bucketSearch_le_one`, `uniform_not_accurate_le` and `kmLearner_queriesAtMost`. They supply heavy-frequency retention, $4/\theta^2$ candidate size on accurate samples and a failure/query analysis. The module explicitly certifies only oracle-query cost, not native polynomial runtime or a packaged $0.9$-success frequency-list algorithm for every Boolean function. |
| 19.19 (bucket-weight estimator) | Lemma | 398 / 414 | **Covered.** `Cslib.BitString.bucketWeight_eq_expect_sample` in [BucketWeight.lean](../CslibFrontier/Foundations/BooleanAnalysis/BucketWeight.lean) is the identity for any coordinate subset $J$. Taking the first $k$ coordinates and $S$ for the prefix frequency gives the source's three-sample expectation. Sampling full cube points leaves unused coordinates, which does not change the uniform expectation. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 19.1, Definition 19.1 (parallel repetition of a two-prover game) | Definition | 385 / 401 | **Covered.** `Cslib.PCP.TwoProverGame` in [TwoProverGame.lean](../CslibFrontier/Computability/PCP/TwoProverGame.lean) and the parallel-repetition coordinate model in [ParallelRepetition/CoordinateModel.lean](../CslibFrontier/Computability/PCP/ParallelRepetition/CoordinateModel.lean). |
| 19.10, Definition 19.10 (Long Code) | Definition | 391 / 407 | **Covered.** `Cslib.BitString.longCode` in [LongCode.lean](../CslibFrontier/Foundations/BooleanAnalysis/LongCode.lean). |
| 19.14, Definition 19.14 (bifolded / folded long-code table) | Definition | 393 / 409 | **Covered.** Folding / antipodal symmetry for Håstad's linear test in [Hastad.lean](../CslibFrontier/Computability/PCP/Approximation/Hastad.lean) and [Hastad/LinearTest.lean](../CslibFrontier/Computability/PCP/Approximation/Hastad/LinearTest.lean). |


### What the existing Fourier and approximation API establishes

- Parallel repetition, small-soundness Label Cover, and the encoded polynomial-time MAX-E3LIN-2
  and imperfect-completeness MAX-E3SAT hardness reductions (`GapExactThreeLin_npHard`,
  `GapLin_npHard_of_lt`, `GapMaxExactThreeSAT_npHard`) are now proved. Remaining endpoints are
  packaging the three-bit test as a uniform PCP verifier (19.5) and Håstad Theorem 6.5 (perfect
  completeness on satisfiable E3-CNF formulas, tracked in [#886](https://github.com/cslib-community/cslib-frontier/issues/886)).
- Heavy-frequency search has finite mathematical and query guarantees. Its polynomial-time
  machine realization is a separate remaining objective from the learning theorem.

## Chapter 20: quantum computation

Snapshot and pin are as in Chapter 18. All 12 numbered results, including appendix 20.A, were
checked against PDF pp. 417–448. Searches covered quantum foundations/circuits/query algorithms,
BQP/counting/space classes, period finding, and pinned Mathlib's unitary and continued-fraction
areas. Negative results retain the qualified meaning above. The class `Cslib.Complexity.BQP`
uses polynomial-time uniform circuits over Hadamard, NOT, CNOT and Toffoli, with explicit input
encoding and measurement of qubit zero. The draft permits arbitrary described elementary
unitaries; the formal equivalence is still [#3350](https://github.com/cslib-community/cslib-frontier/issues/3350).
Finite unitary or oracle-query semantics do not certify gate synthesis, uniformity or machine time.

Disposition counts for Chapters 18–20, recounted from the rows (qualified Covered and Partial
rows counted as Covered and Partial): 21 Covered, 20 Partial, 3 Endpoint not located and
4 Source issue (48 results). Chapter 20 contributes 7 Covered, 2 Partial, 1 Endpoint not located
and 2 Source issue (12 results).

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 20.2 (classical Bell/CHSH bound) | Theorem | 404 / 420 | **Covered.** `Cslib.PCP.TwoProverGame.winProb_chsh_le`, `value_chsh` in [CHSH.lean](../CslibFrontier/Computability/PCP/TwoProverGame/CHSH.lean) give the exact $3/4$ value for uniformly random Boolean questions and XOR/AND winning predicate. `winProb_shared_le_value` in [TwoProverGame.lean](../CslibFrontier/Computability/PCP/TwoProverGame.lean) extends the deterministic bound to shared randomness, as in the draft's averaging argument. |
| 20.7 (BPP equals polynomial probabilistic register time) | Theorem | 407 / 423 | **Endpoint not located.** The BPP verifier definition and uniform Boolean/reversible circuit simulation do not state equivalence with the draft's sequential probabilistic register operations (local functions and fresh random replacement). No explicit simulation of this whole operational model in both directions was located. |
| 20.11 (unitarity characterizations) | Lemma | 409–411 / 425–427 | **Covered.** `Matrix.unitaryGroup_tfae`, `Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM`, `Matrix.mem_unitaryGroup_iff_forall_orthonormal`, `Matrix.mem_unitaryGroup_iff_orthonormal_cols`, and `Matrix.mem_unitaryGroup_iff_orthonormal_rows` in [UnitaryGroup.lean](../CslibFrontier/Foundations/LinearAlgebra/Matrix/UnitaryGroup.lean) prove the five-way equivalence for any square matrix over `[RCLike 𝕜]`, and `Cslib.Quantum.toEuclideanCLM_ket` and `Cslib.Quantum.mem_unitaryGroup_iff_orthonormal_toEuclideanCLM_ket` in [GateMatrix.lean](../CslibFrontier/Computability/Circuit/Quantum/GateMatrix.lean) identify the columns with the computational-basis images $U\lvert j\rangle$ ([checked clients](../CslibFrontierTests/QuantumPolynomial.lean), [#5417](https://github.com/cslib-community/cslib-frontier/issues/5417)). |
| 20.16 (the specified entangled strategy wins at least $0.8$) | Theorem | 414–415 / 430–431 | **Covered.** `Cslib.PCP.TwoProverGame.four_div_five_le_quantumWinProb_chsh_chshRotationStrategy` in [RotationStrategy.lean](../CslibFrontier/Computability/PCP/TwoProverGame/RotationStrategy.lean) proves the bound for the draft's own strategy `chshRotationStrategy`: the EPR pair `bell`, Alice rotating her qubit by $\pi/8$ on $x=1$, Bob rotating his by $-\pi/8$ on $y=1$ (the rotation $\lvert0\rangle\mapsto\cos\theta\lvert0\rangle+\sin\theta\lvert1\rangle$ of the source's computation), and both measuring in the computational basis. Measuring after a unitary is `Cslib.Quantum.POVM.comap`, with `prob_comap` identifying it with measuring the rotated state. The exact value is $(5+\sqrt2)/8=\tfrac14+\tfrac12\cos^2(\pi/8)+\tfrac18$ (`quantumWinProb_chsh_chshRotationStrategy`), from correlations $\cos(2(\alpha-\beta))$. The optimal EPR strategy `chshEPR` attains $\cos^2(\pi/8)$ (`quantumValue_chsh`). [Checked clients](../CslibFrontierTests/CHSHRotationStrategy.lean). |
| 20.17 ($BPP\subseteq BQP$) | Theorem | 416 / 432 | **Covered, with gate-model boundary.** `Cslib.Complexity.BPP_subset_BQP` in [QMA/MA.lean](../CslibFrontier/Computability/Complexity/Classes/QMA/MA.lean) proves the inclusion for every input encoding, using uniformly generated reversible classical circuits and Hadamard-prepared random bits. These are allowed elementary operations in the draft. The converse equivalence between the two full BQP definitions is not needed for this simulation and remains #3350. |
| 20.20 (efficient QFT) | Lemma | 424 / 440 | **Partial.** `Cslib.Quantum.qft`, `qft_apply`, `qft_mulVec` in [Fourier.lean](../CslibFrontier/Foundations/Quantum/Fourier.lean) provide the normalized positive-exponent transform as a unitary on `ZMod N`. The module explicitly does not construct its $O(m^2)$ circuit for $N=2^m$. [#3252](https://github.com/cslib-community/cslib-frontier/issues/3252) and merged [#3267](https://github.com/cslib-community/cslib-frontier/pull/3267) completed only the matrix/exact-period milestone; the ROADMAP retains circuit generation and approximation costs. |
| 20.21 (many good approximate-order samples) | Lemma | 427 / 443 | **Partial.** `Cslib.Quantum.HasExactPeriod.periodFindingOutcome_recover` and `inv_log_add_one_le_periodFindingOutcome_recover` in [PeriodFinding.lean](../CslibFrontier/Algorithms/Quantum/PeriodFinding.lean) give exact recovery probability $\varphi(r)/r\ge1/(\lfloor\log_2r\rfloor+1)$ when $r\mid N$. They do not prove this count of approximate good samples when the Fourier modulus is not divisible by $r$, nor the continued-fraction recovery theorem. Remaining Shor scope is recorded under [#3252](https://github.com/cslib-community/cslib-frontier/issues/3252), not #896. |
| 20.22 (amplitude near a Fourier peak) | Lemma | 427 / 443 | **Source issue.** Literal statement; partial nearby result: “The coefficient” is complex, so “at least $\Omega(1/\sqrt r)$” must refer to its modulus or a specified phase convention. [PeriodFinding.lean](../CslibFrontier/Algorithms/Quantum/PeriodFinding.lean), `Cslib.Quantum.HasExactPeriod.norm_periodState_apply_sq`, gives exact squared moduli for $r\mid N$, not the approximate non-dividing case. Specify the postmeasurement coset state and modulus before formalizing this lemma. |
| 20.23 (factoring succeeds with constant probability) | Lemma | 428–429 / 444–445 | **Source issue.** As printed, the assertion for every nonprime $N$ is false for $N=4$: the unit group is $\{1,3\}$, and its only even-order element is $-1$, which the statement excludes. The factoring algorithm must first handle prime powers/even numbers and use the right condition on $X^{r/2}$, rather than only $X\ne-1$. No corrected native randomized factoring reduction is claimed by the exact-period milestone. |
| 20.24 (nontrivial square root gives a factor) | Lemma | 428 / 444 | **Covered.** `Cslib.Crypto.gcd_sub_one_proper_of_sq_modEq_one` and `Cslib.Crypto.gcd_add_one_proper_of_sq_modEq_one` in [RSAAttacks.lean](../CslibFrontier/Crypto/Computational/RSAAttacks.lean) prove $1<\gcd(y-1,N)<N$ and $1<\gcd(y+1,N)<N$ for any $N,y\in\mathbb N$ satisfying $y^2\equiv1\pmod N$, $y\not\equiv1\pmod N$ and $y+1\not\equiv0\pmod N$, with RSA-descriptor specializations `RSADesc.gcd_sub_one_proper` and `RSADesc.gcd_add_one_proper` ([checked clients](../CslibFrontierTests/Crypto/RSAAttacks.lean), [#5417](https://github.com/cslib-community/cslib-frontier/issues/5417)). |
| 20.25 ($BQP\subseteq PSPACE$) | Theorem | 429–430 / 445–446 | **Covered for library BQP; gate set qualified.** [`Cslib.Complexity.BQP_subset_PSPACE`](../CslibFrontier/Computability/Complexity/Classes/BQP/Counting.lean) composes `BQP_subset_PP` with `PP_subset_PSPACE` ([Counting/Space.lean](../CslibFrontier/Computability/Complexity/Classes/Counting/Space.lean)). It holds for the library's uniform circuits over {Hadamard, NOT, CNOT, Toffoli} and the native TM space class. Transferring from all draft elementary gates requires the representation/precision equivalence tracked by [#3350](https://github.com/cslib-community/cslib-frontier/issues/3350). |
| 20.26 (continued-fraction best approximation) | Theorem | 432 / 448 | **Covered, corrected source statement.** `Real.abs_sub_convergent_lt` in [BestApproximation.lean](../CslibFrontier/Foundations/NumberTheory/ContinuedFractions/BestApproximation.lean) proves that for every real $\alpha$ and $n\ge1$, its $n$-th convergent $a/b$ satisfies $\lvert\alpha-a/b\rvert<\lvert\alpha-c/d\rvert$ for every distinct fraction $c/d$ with $0<d\le b$, where $b$ is the reduced positive denominator. `GenContFract.abs_sub_convs_lt` gives the continuant-denominator version. The source reverses the inequality, includes $c/d=a/b$, and omits the positive-index restriction: for $\alpha=0.7$, the zeroth convergent $0/1$ loses to $1/1$. Rational inputs are included before termination; at and after termination the repeated final convergent equals $\alpha$ and has zero error. Integer inputs are exact at every index. [Checked clients](../CslibFrontierTests/ContinuedFractionBestApproximation.lean), [#5444](https://github.com/cslib-community/cslib-frontier/issues/5444). No algorithmic runtime or approximate order-finding result is claimed. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 20.6, Definition 20.6 (probabilistic computation via stochastic operations) | Definition | 406 / 422 | **Partial.** `Turing.MultiTapePTM` in [Probabilistic.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic.lean) models probabilistic Turing machines; the draft's classical probabilistic-register formulation of Section 20.2 is pedagogical setup for Definition 20.13. |
| 20.13, Definition 20.13 (quantum computation and uniform quantum circuits) | Definition | 412 / 428 | **Covered.** `Cslib.Quantum.Circuit` in [Circuit/Quantum/Basic.lean](../CslibFrontier/Computability/Circuit/Quantum/Basic.lean) and uniform polynomial-time quantum circuit families in [Classes/BQP.lean](../CslibFrontier/Computability/Complexity/Classes/BQP.lean). |
| 20.14, Definition 20.14 (the class BQP) | Definition | 412 / 428 | **Covered.** `Cslib.Complexity.BQP` in [Classes/BQP.lean](../CslibFrontier/Computability/Complexity/Classes/BQP.lean). |
| 20.19, Definition 20.19 (Quantum Fourier Transform) | Definition | 424 / 440 | **Covered.** `Cslib.Quantum.qft` in [Quantum/Fourier.lean](../CslibFrontier/Foundations/Quantum/Fourier.lean). |


### What the existing quantum API establishes

- The unnumbered Deutsch–Jozsa discussion has an exact one-query endpoint,
  `Cslib.Quantum.deutschJozsa_regProb_eq_bitVal` and `deutschJozsa_separation` in
  [DeutschJozsa.lean](../CslibFrontier/Computability/QueryComplexity/Quantum/DeutschJozsa.lean).
  These use a phase oracle and the constant/balanced promise, not a native time bound.
- The unnumbered Grover discussion has `Cslib.Quantum.run_grover_of_weight` and
  `grover_success` in [Grover.lean](../CslibFrontier/Computability/QueryComplexity/Quantum/Grover.lean),
  including the single-mark success bound $1-1/N$ with at most $\pi\sqrt N/4$ queries.
  This counts oracle queries; it does not by itself prove the displayed native SAT runtime.
- The unnumbered Simon discussion has decision guarantees `Cslib.Quantum.simonAlg_spec` in
  [Simon.lean](../CslibFrontier/Computability/QueryComplexity/Quantum/Simon.lean), and recovery in
  [SimonSearch.lean](../CslibFrontier/Computability/QueryComplexity/Quantum/SimonSearch.lean).
  They use bit queries to an encoded truth table, rather than one unit-cost whole-value query.
  Native polynomial-time Gaussian-elimination postprocessing remains a separate resource obligation
  in [#2991](https://github.com/cslib-community/cslib-frontier/issues/2991).
- [#896](https://github.com/cslib-community/cslib-frontier/issues/896) is the closed quantum
  foundations/Grover/counting track, not the Shor issue. The open full Shor objective is recorded
  in `ROADMAP.md`, with the closed exact-period milestone [#3252](https://github.com/cslib-community/cslib-frontier/issues/3252).
  Full gate-set universality remains [#3350](https://github.com/cslib-community/cslib-frontier/issues/3350).

## Chapter 21: logical characterizations and proof complexity

Snapshot: `b91d5151fd7dc665a5e3efcb466077caf44e690d` (2026-11-12), CSLib pin
`ee99dd30bd1a9f466c25a51b39a5cb0bfe4d2342`. The two numbered result headings on PDF pp. 450–452 were checked, including the unfinished Fagin entry. Karchmer–Wigderson is 13.18 in this source version. Named logical results do not fill a missing source statement automatically.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 21.2 (Fagin) | Theorem | 435 / 451 | **Unverified.** The entire draft statement is “To be written.” There is consequently no source contract to compare. The actual library theorem `Cslib.Logic.ESO.definable_iff_queryLanguage_mem_NP` in [Converse](../CslibFrontier/Computability/Complexity/Fagin/Converse.lean) characterizes isomorphism-closed classes of finite relational structures with finite vocabulary, using explicit `encStructure` and native multitape NP. This is strong nearby coverage, not verification of unwritten text. |
| 21.4 (polynomially bounded proofs) | Theorem | 435 / 451 | **Covered (corrected statement); source issue.** The printed statement says SAT has polynomial proof complexity iff NP = coNP. SAT already has short assignment certificates; the intended problem must be UNSAT/tautologies. `Cslib.Complexity.ProofSystem.NP_eq_coNP_iff_exists_polynomiallyBounded` in [ProofSystem](../CslibFrontier/Computability/Complexity/ProofSystem.lean) proves the corrected UNSAT statement. Its Cook–Reckhow system is a polynomial-time surjection from bit strings, with a general verifier-to-surjection bridge for nonempty decodable languages. This is not a proof of the literal SAT formulation. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 21.3, Definition 21.3 (propositional proof system) | Definition | 435 / 451 | **Covered.** `Cslib.Complexity.ProofSystem` in [ProofSystem.lean](../CslibFrontier/Computability/Complexity/ProofSystem.lean) (Cook–Reckhow polynomial-time surjection formulation, equivalent to Definition 21.3 for polynomial boundedness). |



## Chapter 22: natural proofs

Snapshot: `b91d5151fd7dc665a5e3efcb466077caf44e690d` (2026-11-12), CSLib pin
`ee99dd30bd1a9f466c25a51b39a5cb0bfe4d2342`. All four numbered results were checked on PDF pp. 453–459, consistently with [#4712](https://github.com/cslib-community/cslib-frontier/pull/4712), [#4713](https://github.com/cslib-community/cslib-frontier/pull/4713) and [the inventory](README.md#remaining-collection-work). Formal measures take nonnegative integer values and need not be invariant under complementation.

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 22.1 (formal-measure formula bound) | Theorem | 438 / 454 | **Partial.** `Cslib.Circuits.Boolean.FormalComplexityMeasure.le_leafSize` in [FormalComplexityMeasure](../CslibFrontier/Computability/Circuit/Boolean/FormalComplexityMeasure.lean) proves the source literal/AND/OR induction for constant-free De Morgan formulas. Repository constants cost zero input leaves, whereas the source axioms do not force their measure to vanish. [#4712](https://github.com/cslib-community/cslib-frontier/pull/4712) deliberately preserves this restriction; no unrestricted zero-cost-constant formula claim is covered. |
| 22.2 (quarter density) | Lemma | 438 / 454 | **Covered.** `Cslib.Circuits.Boolean.FormalComplexityMeasure.card_le_four_mul_card` in [FormalComplexityMeasure](../CslibFrontier/Computability/Circuit/Boolean/FormalComplexityMeasure.lean) proves $\#\mathcal B_n\le4\#\{g:c\le4\mu(g)\}$ if $c\le\mu(f)$. This is the exact finite integer interpretation of density at least $1/4$ above $c/4$, with no complement invariance or independence assumption; [#4712](https://github.com/cslib-community/cslib-frontier/pull/4712). |
| 22.3 (density amplification) | Theorem | 438 / 454 | **Source issue.** [Certificate](../CslibFrontier/Computability/Circuit/Boolean/FormalComplexityMeasure/Certificate.lean) proves `Cslib.Circuits.Boolean.acceptedCertificateMeasure_singleton` (measure $n$) and `card_le_two_mul_card_zero_acceptedCertificateMeasure` (at least half the truth tables have measure zero). [#4713](https://github.com/cslib-community/cslib-frontier/pull/4713) therefore refutes an unrestricted positive real threshold for the same measure, even with linearly growing witnesses. It proves neither a superlinear-witness counterexample nor amplification. Published Razborov–Rudich Theorem 5.1(b) has the missing additive $-n$ loss and remains open under [#4711](https://github.com/cslib-community/cslib-frontier/issues/4711). |
| 22.9 (Razborov–Rudich barrier) | Theorem | 441 / 457 | **Partial.** `Cslib.Circuits.Boolean.not_isUseful_PPoly_of_isNatural` in [NaturalProof](../CslibFrontier/Computability/Circuit/Boolean/NaturalProof.lean) proves a barrier against P/poly-natural useful properties under explicit exponential circuit security of a small keyed truth-table family. `NaturalProof.IsNatural.PPoly_of_P` connects native P constructivity to P/poly. This is a stronger nonuniform security hypothesis than the draft’s uniform exponential-time distinguisher definition. The final factoring/discrete-log subexponential algorithms and equivalence to that precise security convention were not located; the generic barrier alone does not establish the bundled cryptographic conclusion. |

### Numbered definitions

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 22.4, Definition 22.4 (P-natural property useful against P/poly) | Definition | 439 / 455 | **Covered.** `Cslib.Circuits.Boolean.NaturalProof.IsNatural` in [NaturalProof.lean](../CslibFrontier/Computability/Circuit/Boolean/NaturalProof.lean). |
| 22.10, Definition 22.10 (pseudorandom function generator) | Definition | 441 / 457 | **Covered.** `Cslib.Crypto.PseudorandomFunction` in [PseudorandomFunction.lean](../CslibFrontier/Crypto/Computational/PseudorandomFunction.lean) (uniform PPT distinguisher model). |



### What the existing natural-proofs API establishes

- The measure bound is for constant-free formulas, and the quarter-density theorem is exact.
- The certificate example is an original obstruction to unrestricted draft 22.3, not a proof of corrected amplification.
- The natural-proofs barrier states its nonuniform circuit-security hypothesis explicitly; the draft’s factoring/discrete-log consequence needs further bridges.

## Remaining audit work

Chapters 1–22 now have chapter-specific records above, and every chapter's exercises are
classified here or in the [exercise inventory](arora-barak-2007-exercises.md). These are
snapshot-qualified audit records, not proofs of the remaining theory endpoints. The first
implementation milestones for
§22.1 are [#4712](https://github.com/cslib-community/cslib-frontier/pull/4712) and
[#4713](https://github.com/cslib-community/cslib-frontier/pull/4713); the latter distinguishes
the literal unrestricted draft 22.3 from the published theorem with an additive loss.
The full book-wide mapping and corrected density-amplification theorem remain open in
[#4711](https://github.com/cslib-community/cslib-frontier/issues/4711). This chapter audit does
not claim ownership of linked implementation issues or mark the overall objective complete.
