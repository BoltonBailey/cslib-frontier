# Dwork–Roth (2014) coverage audit

Primary source: Cynthia Dwork and Aaron Roth, *The Algorithmic Foundations of Differential Privacy*, *Foundations and Trends in Theoretical Computer Science* 9(3–4), 211–407, 2014 (DOI `10.1561/0400000042`), author-hosted open PDF at <https://www.cis.upenn.edu/~aaroth/Papers/privacybook.pdf> (281 PDF pages; SHA-256 `599bb0add9a0ec7bf85a6561dbc7619f45403892a19084eb1fe622352ef91ef7`).
Page numbers below are formatted as `printed / PDF` (in the main text and appendices of this PDF, `PDF page = printed page + 4`).

Snapshot verified against `origin/main` commit `979cf21b13b7668c4f636d86fedee7f1909b7c39` (checked 2026-11-29 UTC), inspecting `CslibFrontier/Privacy/DifferentialPrivacy/`, `CslibFrontier/Probability/`, `CslibFrontier/MachineLearning/`, `CslibFrontier/GameTheory/`, `CslibFrontier/Foundations/`, `CslibFrontierResults/`, and pinned `cslib`.
Every cited Lean declaration was checked directly in source; model differences (discrete `PMF` output spaces and Hamming row-tuple adjacency vs. histogram `ℓ₁` adjacency, discrete vs. continuous Laplace noise) are recorded explicitly in each row.

## Summary by Kind

| Kind | Total | Not reusable | Not reusable % | Formalizable | Covered | Source corrected | Partial | Source issue | Not located | Covered % (of formalizable) | Covered % (of total) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Definition | 71 | 3 | 4.2% | 68 | 13 | 0 | 19 | 0 | 36 | 19.1% | 18.3% |
| Theorem | 86 | 2 | 2.3% | 84 | 17 | 3 | 6 | 0 | 58 | 23.8% | 23.3% |
| Lemma | 38 | 16 | 42.1% | 22 | 6 | 0 | 5 | 0 | 11 | 27.3% | 15.8% |
| Exercise | 0 | 0 | — | 0 | 0 | 0 | 0 | 0 | 0 | — | — |
| **Total** | **195** | **21** | **10.8%** | **174** | **36** | **3** | **30** | **0** | **105** | **22.4%** | **20.0%** |

### Rationale for `Not reusable` classifications

Of the 195 numbered items in the monograph, 21 (10.8%) are classified as **Not reusable** and excluded from the 174-item formalizable denominator (note that Dwork & Roth contains no end-of-chapter exercise sets, so `Exercise` has 0 items and narrative Examples are bucketed under `Lemma`):

- **Motivating narrative examples (9 items: Examples 3.3–3.7, 4.1, 7.1–7.3):** Concrete pedagogical anecdotes (census first names, four-bidder pumpkin pricing, Bob's lifetime privacy budget, LASSO feature selection, and trusted-analyst policy scenarios) that motivate general definitions or instantiate a theorem on fixed numbers without introducing reusable abstractions or theorems. Concrete sanity checks like Example 3.6 and Example 3.7 belong in `CslibFrontierTests/`, where they are already checked.
- **Informal prose remarks and restatements (7 items: Remarks 2.1, 3.1, 5.1, 5.2, 11.1, 12.1, and Claim 8.6):** Floating-point engineering caveats, folklore pointers without proof (Gumbel Max Trick), cross-chapter analogies, and Claim 8.6 (explicitly titled *Informal Restatement of Corollary 8.5*).
- **Verbatim cross-chapter duplicate restatements (5 items: Theorem 6.9 = Theorem 6.1; Definitions 12.4, 12.5, 12.7 = Definitions 11.4, 11.5, 11.3; Theorem A.1 = Theorem 3.22):** The monograph reprints earlier definitions and theorem statements verbatim for local self-containment; each is tracked once at its first appearance and marked `Not reusable` at its duplicate to prevent double-counting.

## Chapter 1: The Promise of Differential Privacy

Prose motivation, privacy-preserving data analysis background, and bibliographic notes (printed pp. 5–10 / PDF pp. 9–14). Contains no numbered definitions, theorems, lemmas, or exercises.

## Chapter 2: Basic Terms

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| Definition 2.1, Probability simplex | Definition | 16 / 20 | **Covered.** Discrete probability distributions are formalized by Mathlib `PMF` (used throughout [Basic.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Basic.lean)) and `stdSimplex`. |
| Definition 2.2, Randomized algorithm | Definition | 16 / 20 | **Covered.** Modeled as `M : D → PMF R` in [Basic.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Basic.lean) for discrete output spaces. |
| Definition 2.3, Distance between databases | Definition | 17 / 21 | **Partial.** Row-tuple Hamming adjacency `Cslib.Privacy.HammingAdjacent` in [Hamming.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Hamming.lean) and histogram counts `Cslib.Privacy.rowCount` with histogram excess `Cslib.Privacy.countExcess` in [SmallUniverse.lean](../CslibFrontier/Privacy/DifferentialPrivacy/SmallUniverse.lean) are formalized; the default histogram `ℓ₁` norm on `ℕ^card(X)` is not defined as a standalone adjacency relation. |
| Definition 2.4, Differential privacy | Definition | 17 / 21 | **Covered.** `Cslib.Privacy.DifferentiallyPrivate` in [Basic.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Basic.lean), parametric in the adjacency relation `Adj` (instantiated with `Cslib.Privacy.HammingAdjacent` in [Hamming.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Hamming.lean)) and characterized by `Cslib.Privacy.DifferentiallyPrivate.iff_hockeyStick_le` and `Cslib.Privacy.DifferentiallyPrivate.iff_apply_le`. |
| Proposition 2.1, Post-processing | Theorem | 19 / 23 | **Covered.** `Cslib.Privacy.DifferentiallyPrivate.bind` (randomized post-processing) and `Cslib.Privacy.DifferentiallyPrivate.map` (deterministic post-processing) in [Basic.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Basic.lean). |
| Theorem 2.2, Group privacy | Theorem | 20 / 24 | **Covered.** `Cslib.Privacy.DifferentiallyPrivate.hammingDist_le_of_pure` (`(k ε, 0)`-DP), `Cslib.Privacy.DifferentiallyPrivate.hammingDist_le`, and `Cslib.Privacy.DifferentiallyPrivate.hammingDist_le'` (the footnote's `(k ε, k exp((k - 1) ε) δ)` bound) in [Hamming.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Hamming.lean) for Hamming distance. |
| Remark 2.1, Floating-point implementation caution | Lemma | 26 / 30 | **Not reusable.** Implementation-specific prose warning about IEEE floating-point rounding leaking output support in real-valued mechanisms; contains no formal mathematical theorem or reusable specification. |

## Chapter 3: Basic Techniques and Composition Theorems

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| Theorem 3.1, Additive Chernoff bound | Theorem | 29 / 33 | **Covered.** `Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul` and `Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul` in [Concentration.lean](../CslibFrontier/Probability/Concentration.lean) for independent `[0, 1]`-valued discrete random variables. |
| Theorem 3.2, Multiplicative Chernoff bound | Theorem | 29 / 33 | **Covered (source corrected).** The printed upper tail `exp(-m μ ε² / 3)` omits the required hypothesis `0 ≤ ε ≤ 1` (fails e.g. for `m = 1`, `X₁ ~ Bern(1/100)`, `ε = 98`). `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one` (with `0 ≤ δ ≤ 1`), `Cslib.Probability.PMF.pi_sum_ge_one_add_mul` (`exp(-δ² μ / (2 + δ))` for all `δ ≥ 0`), and `Cslib.Probability.PMF.pi_sum_le_one_sub_mul` in [Chernoff.lean](../CslibFrontier/Probability/Chernoff.lean) prove the corrected discrete-PMF bounds. |
| Theorem 3.3, Azuma's inequality (bounded conditional oscillation) | Theorem | 29 / 33 | **Partial.** The independent-coordinate McDiarmid form with exponent `-2 t² / ∑ c_i²` is proved as `Cslib.Probability.HasBoundedDifferences.pi_ge_mean_add` in [BoundedDifferences.lean](../CslibFrontier/Probability/BoundedDifferences.lean), and the general adapted-martingale Azuma form is `Cslib.Probability.PMF.seqProcess_ge_le` in [Azuma.lean](../CslibFrontier/Probability/Azuma.lean) (with `-t² / (2 ∑ c_i²)` for `abs(X_{k+1} - X_k) ≤ c_k`); the non-independent conditional-oscillation statement with constant `2` is not unified into one theorem. |
| Theorem 3.4, Stirling's approximation (Robbins two-sided bounds) | Theorem | 29 / 33 | **Not located.** Mathlib supplies `Stirling.le_factorial_stirling` and asymptotic convergence, but neither Mathlib nor `CslibFrontier` contains the two-sided Robbins bounds with `exp(1 / (12 n + 1))` and `exp(1 / (12 n))`. |
| Claim 3.5, Randomized response is (ln 3, 0)-DP | Lemma | 30 / 34 | **Covered.** `Cslib.Privacy.randomizedResponse`, `Cslib.Privacy.differentiallyPrivate_randomizedResponse`, `Cslib.Privacy.differentiallyPrivate_randomizedResponse_iff` (sharpness), `Cslib.Privacy.differentiallyPrivate_randomizedResponseSurvey`, and unbiasedness `Cslib.Privacy.sum_eval_randomizedResponseSurvey_mul_estimator` in [RandomizedResponse.lean](../CslibFrontier/Privacy/DifferentialPrivacy/RandomizedResponse.lean). |
| Definition 3.1, ℓ₁-sensitivity | Definition | 31 / 35 | **Partial.** Scalar sensitivity `Cslib.Privacy.Sensitivity` and uniform outcome sensitivity `Cslib.Privacy.PointwiseSensitivity` are defined in [Sensitivity.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Sensitivity.lean); vector-valued `ℓ₁`-sensitivity for `f : ℕ^card(X) → ℝ^k` is not defined separately. |
| Definition 3.2, The Laplace distribution | Definition | 31 / 35 | **Partial.** The discrete Laplace / two-sided geometric distribution `Cslib.Privacy.discreteLaplace` and `Cslib.Privacy.twoSidedGeometric` on `ℤ` are in [DiscreteLaplace.lean](../CslibFrontier/Privacy/DifferentialPrivacy/DiscreteLaplace.lean); the continuous Laplace density on `ℝ` is not defined. |
| Definition 3.3, The Laplace mechanism | Definition | 32 / 36 | **Partial.** Discrete scalar additive-noise release `Cslib.Privacy.addNoise` with `Cslib.Privacy.discreteLaplace` is in [DiscreteLaplace.lean](../CslibFrontier/Privacy/DifferentialPrivacy/DiscreteLaplace.lean); the continuous `ℝ^k`-valued Laplace mechanism is not formalized. |
| Theorem 3.6, Laplace mechanism is (ε, 0)-DP | Theorem | 32 / 36 | **Partial.** The discrete scalar analogue `Cslib.Privacy.differentiallyPrivate_addNoise_discreteLaplace` (and `Cslib.Privacy.DifferentiallyPrivate.addNoise`) is proved in [DiscreteLaplace.lean](../CslibFrontier/Privacy/DifferentialPrivacy/DiscreteLaplace.lean); the continuous `ℝ^k` density proof is not formalized. |
| Example 3.1, Counting queries | Definition | 32 / 36 | **Partial.** Concrete counting-query classes `Cslib.Privacy.subsetCount` ([Reconstruction.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Reconstruction.lean)) and `Cslib.Privacy.oneWayMarginals` ([Packing.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Packing.lean)) are formalized, without a generic continuous-Laplace counting-query wrapper. |
| Example 3.2, Histogram queries | Definition | 33 / 37 | **Partial.** Dataset histograms `Cslib.Privacy.rowCount` are defined in [SmallUniverse.lean](../CslibFrontier/Privacy/DifferentialPrivacy/SmallUniverse.lean); the `ℓ₁`-sensitivity-1 continuous Laplace histogram release is not formalized. |
| Fact 3.7, Laplace tail probability Pr[abs(Y) ≥ t b] = exp(-t) | Lemma | 33 / 37 | **Partial.** Discrete Laplace tail bounds `Cslib.Privacy.discreteLaplace_toOuterMeasure_le_natAbs` and `Cslib.Privacy.discreteLaplace_toOuterMeasure_lt_abs_le` are in [DiscreteLaplace.lean](../CslibFrontier/Privacy/DifferentialPrivacy/DiscreteLaplace.lean); the continuous Laplace tail equality is not formalized. |
| Theorem 3.8, Laplace mechanism ℓ∞ accuracy bound | Theorem | 34 / 38 | **Not located.** Only scalar discrete error law `Cslib.Privacy.addNoise_toOuterMeasure_le_natAbs_sub` exists in [DiscreteLaplace.lean](../CslibFrontier/Privacy/DifferentialPrivacy/DiscreteLaplace.lean); the `k`-coordinate `ℓ∞` union-bound accuracy theorem for the continuous Laplace mechanism is not formalized. |
| Example 3.3, First names census illustration | Lemma | 34 / 38 | **Not reusable.** Informal motivating prose plugging `k = 10,000` census names into Theorem 3.8; adds no general theorem or reusable construction beyond Theorem 3.8. |
| Example 3.4, Most common medical condition | Lemma | 35 / 39 | **Not reusable.** Informal narrative scenario motivating the Report Noisy Max algorithm; the formal privacy result is tracked at Claim 3.9. |
| Claim 3.9, Report Noisy Max is (ε, 0)-DP | Lemma | 35 / 39 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Example 3.5, Pumpkins pricing auction | Lemma | 37 / 41 | **Not reusable.** Concrete four-bidder (`$1.00, $1.00, $1.00, $3.01`) motivating story showing why additive output noise fails for discontinuous utilities prior to Definition 3.4; no general reusable theorem. |
| Definition 3.4, The exponential mechanism | Definition | 38 / 42 | **Covered.** `Cslib.Privacy.exponentialMechanism` (with `Cslib.Privacy.exponentialMechanism_apply`) in [ExponentialMechanism.lean](../CslibFrontier/Privacy/DifferentialPrivacy/ExponentialMechanism.lean) over finite nonempty output spaces. |
| Theorem 3.10, Exponential mechanism is (ε, 0)-DP | Theorem | 38 / 42 | **Covered.** `Cslib.Privacy.differentiallyPrivate_exponentialMechanism` in [ExponentialMechanism.lean](../CslibFrontier/Privacy/DifferentialPrivacy/ExponentialMechanism.lean). |
| Theorem 3.11, Exponential mechanism utility bound (with card(R) / card(R_OPT)) | Theorem | 39 / 43 | **Covered.** `Cslib.Privacy.exponentialMechanism_toOuterMeasure_utility_le_opt_sub` (and intermediate bound `Cslib.Privacy.exponentialMechanism_toOuterMeasure_utility_le`) in [ExponentialMechanism.lean](../CslibFrontier/Privacy/DifferentialPrivacy/ExponentialMechanism.lean). |
| Corollary 3.12, Exponential mechanism utility bound (with ln card(R)) | Theorem | 40 / 44 | **Covered.** `Cslib.Privacy.exponentialMechanism_toOuterMeasure_utility_le_opt_sub_log_card` in [ExponentialMechanism.lean](../CslibFrontier/Privacy/DifferentialPrivacy/ExponentialMechanism.lean). |
| Example 3.6, Best of two medical conditions | Lemma | 40 / 44 | **Not reusable.** Concrete two-outcome (`0` vs `c`) numerical instantiation of Corollary 3.12 (exercised as a checked test in [SparseVector.lean](../CslibFrontierTests/Privacy/SparseVector.lean)); adds no general library API beyond Corollary 3.12. |
| Theorem 3.13, Report One-Sided Noisy Arg-Max is ε-DP | Theorem | 41 / 45 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Remark 3.1, Gumbel Max Trick remark | Lemma | 41 / 45 | **Not reusable.** Informal bibliographic remark citing the folklore Gumbel Max Trick without a formal statement or proof in the monograph. |
| Theorem 3.14, Two-fold pure composition | Theorem | 42 / 46 | **Covered.** Special case `δ₁ = δ₂ = 0` of `Cslib.Privacy.DifferentiallyPrivate.prod` in [Composition.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Composition.lean). |
| Corollary 3.15, k-fold pure composition | Theorem | 43 / 47 | **Covered.** Special case `δ = 0` of `Cslib.Privacy.DifferentiallyPrivate.adaptiveComposition` in [Composition.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Composition.lean). |
| Theorem 3.16, k-fold (ε_i, δ_i)-DP non-adaptive composition | Theorem | 43 / 47 | **Covered.** `Cslib.Privacy.DifferentiallyPrivate.prod` (2-fold) and `Cslib.Privacy.DifferentiallyPrivate.adaptiveComposition` (general `k`-fold adaptive version) in [Composition.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Composition.lean). |
| Definition 3.5, KL-divergence (relative entropy) | Definition | 43 / 47 | **Covered.** Mathlib `InformationTheory.klDiv`, bridged to discrete `PMF` by `Cslib.Probability.PMF.toReal_klDiv_toMeasure` and `Cslib.Probability.PMF.klDiv_toMeasure_eq_ofReal` in [Divergence.lean](../CslibFrontier/Probability/Divergence.lean). |
| Definition 3.6, Max divergence and δ-approximate max divergence | Definition | 43 / 47 | **Partial.** Hockey-stick divergence `Cslib.Probability.PMF.hockeyStick` ([HockeyStick.lean](../CslibFrontier/Probability/HockeyStick.lean)), Rényi divergence `Cslib.Probability.PMF.renyiDiv` ([Renyi.lean](../CslibFrontier/Probability/Renyi.lean)), and pointwise ratio bounds capture the same notions, without standalone `D_∞` / `D_∞^δ` definitions. |
| Remark 3.2, D_∞ and D_∞^δ characterization of differential privacy | Lemma | 44 / 48 | **Partial.** The equivalent hockey-stick and pointwise characterizations are proved as `Cslib.Privacy.DifferentiallyPrivate.iff_hockeyStick_le` and `Cslib.Privacy.DifferentiallyPrivate.iff_apply_le` in [Basic.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Basic.lean), rather than via `D_∞` and `D_∞^δ`. |
| Lemma 3.17, Approximate max divergence via δ-close distribution | Lemma | 44 / 48 | **Partial.** The sub-probability splitting direction `Cslib.Probability.PMF.exists_subprob_of_hockeyStick_le` is proved in [HockeyStick.lean](../CslibFrontier/Probability/HockeyStick.lean) for advanced composition; the full two-sided probability-distribution equivalence with total variation distance `Δ(Y, Y') ≤ δ` is not formalized. |
| Lemma 3.18, Symmetric max-divergence bound implies KL ≤ ε (exp(ε) - 1) | Lemma | 47 / 51 | **Partial.** The stronger order-`α` Rényi divergence bound for all `α > 1`, `Cslib.Privacy.renyiDiv_le_of_le_mul` (`ε tanh(ε / 2) + (α - 1) ε² / 2`), is proved in [PrivacyLoss.lean](../CslibFrontier/Privacy/DifferentialPrivacy/PrivacyLoss.lean); the `α → 1` KL-divergence limit `ε (exp(ε) - 1)` is not stated separately. |
| Lemma 3.19, Azuma's inequality for bounded martingale increments | Lemma | 47 / 51 | **Covered.** `Cslib.Probability.PMF.seqProcess_ge_le` (and `Cslib.Probability.PMF.seqProcess_abs_sub_ge_le`) in [Azuma.lean](../CslibFrontier/Probability/Azuma.lean) for discrete-time adapted martingales with bounded increments. |
| Definition 3.7, k-fold adaptive composition experiment | Definition | 49 / 53 | **Covered.** Modeled by `Cslib.Privacy.adaptiveComposition` in [Composition.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Composition.lean) and the adaptive-adversary coin/dataset/mechanism experiment in `Cslib.Privacy.DifferentiallyPrivate.advancedComposition_experiment` in [AdvancedComposition.lean](../CslibFrontier/Privacy/DifferentialPrivacy/AdvancedComposition.lean). |
| Theorem 3.20, Advanced composition | Theorem | 49 / 53 | **Covered.** `Cslib.Privacy.DifferentiallyPrivate.advancedComposition` and `Cslib.Privacy.DifferentiallyPrivate.advancedComposition_experiment` (derived from the sharper `tanh` bound `Cslib.Privacy.DifferentiallyPrivate.advancedComposition_sqrt`) in [AdvancedComposition.lean](../CslibFrontier/Privacy/DifferentialPrivacy/AdvancedComposition.lean) for `δ' > 0` and symmetric adjacency. |
| Corollary 3.21, Per-round privacy budget for target (ε₀, k δ + δ') | Theorem | 52 / 56 | **Covered (source corrected).** The printed statement assumes only `0 < ε₀ < 1` and `δ' > 0`, which fails when `ε₀ > 4 ln(1 / δ')` (e.g. `k = 1, ε₀ = 0.9, δ' = 0.999`). `Cslib.Privacy.DifferentiallyPrivate.advancedComposition_of_target` in [AdvancedComposition.lean](../CslibFrontier/Privacy/DifferentialPrivacy/AdvancedComposition.lean) proves the corollary under the corrected hypothesis `ε₀ ≤ 8 ln(1 / δ')`. |
| Example 3.7, Bob's k = 10,000 databases | Lemma | 52 / 56 | **Not reusable.** Concrete arithmetic instantiation of Corollary 3.21 at `k = 10,000` (checked as a test case in [AdvancedComposition.lean](../CslibFrontierTests/Privacy/AdvancedComposition.lean)); adds no general theorem beyond Corollary 3.21. |
| Definition 3.8, ℓ₂-sensitivity | Definition | 53 / 57 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 3.22, Gaussian mechanism is (ε, δ)-DP | Theorem | 53 / 57 | **Not located.** Continuous Gaussian mechanism privacy is not yet formalized in `CslibFrontier/Privacy/`. |
| Algorithm 1, AboveThreshold | Definition | 57 / 61 | **Partial.** Discrete-Laplace version `Cslib.Privacy.aboveThreshold` and `Cslib.Privacy.aboveThresholdMechanism` on finite lists of queries live in [AboveThreshold.lean](../CslibFrontier/Privacy/DifferentialPrivacy/AboveThreshold.lean); continuous Laplace and interactive adaptive queries within a single run remain open. |
| Theorem 3.23, AboveThreshold is (ε, 0)-DP | Theorem | 57 / 61 | **Partial.** Proved for discrete Laplace noise on finite query lists by `Cslib.Privacy.DifferentiallyPrivate.aboveThresholdMechanism` and `Cslib.Privacy.differentiallyPrivate_aboveThreshold_discreteLaplace` in [AboveThreshold.lean](../CslibFrontier/Privacy/DifferentialPrivacy/AboveThreshold.lean); continuous Laplace and intra-run adaptivity remain open. |
| Definition 3.9, Accuracy for AboveThreshold / Sparse | Definition | 58 / 62 | **Covered.** `Cslib.Privacy.ThresholdAccurate` in [AboveThreshold.lean](../CslibFrontier/Privacy/DifferentialPrivacy/AboveThreshold.lean). |
| Theorem 3.24, AboveThreshold accuracy bound | Theorem | 59 / 63 | **Partial.** Proved for discrete Laplace noise by `Cslib.Privacy.aboveThreshold_discreteLaplace_toOuterMeasure_not_accurate_le` and `Cslib.Privacy.aboveThreshold_discreteLaplace_toOuterMeasure_not_thresholdAccurate_le` in [AboveThreshold.lean](../CslibFrontier/Privacy/DifferentialPrivacy/AboveThreshold.lean); continuous Laplace version remains open. |
| Theorem 3.25, Sparse is (ε, δ)-DP | Theorem | 60 / 64 | **Partial.** The `δ = 0` discrete-Laplace case is proved by `Cslib.Privacy.DifferentiallyPrivate.sparse`, `Cslib.Privacy.differentiallyPrivate_sparse_discreteLaplace`, and `Cslib.Privacy.differentiallyPrivate_sparse_sparseStream_discreteLaplace` in [AboveThreshold.lean](../CslibFrontier/Privacy/DifferentialPrivacy/AboveThreshold.lean); the `δ > 0` advanced-composition case and continuous Laplace remain open. |
| Algorithm 2, Sparse | Definition | 61 / 65 | **Partial.** `Cslib.Privacy.sparse` and `Cslib.Privacy.sparseStream` in [AboveThreshold.lean](../CslibFrontier/Privacy/DifferentialPrivacy/AboveThreshold.lean) formalize the `δ = 0` discrete-Laplace adaptive composition of `c` AboveThreshold rounds; continuous Laplace and `δ > 0` parameterization remain open. |
| Theorem 3.26, Sparse accuracy bound | Theorem | 62 / 66 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 3.27, NumericSparse is (ε, δ)-DP | Theorem | 62 / 66 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Algorithm 3, NumericSparse | Definition | 63 / 67 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Definition 3.10, Numeric accuracy | Definition | 63 / 67 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 3.28, NumericSparse accuracy bound | Theorem | 63 / 67 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |

## Chapter 4: Releasing Linear Queries with Correlated Error

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| Example 4.1, d Boolean features database universe | Lemma | 69 / 73 | **Not reusable.** Informal motivating example illustrating that a universe of `d` Boolean attributes has size `2^d`; contains no formal theorem or reusable construction. |
| Algorithm 4, The Small Database Mechanism (SmallDB) | Definition | 70 / 74 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Proposition 4.1, SmallDB is (ε, 0)-DP | Theorem | 70 / 74 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 4.2, Existence of accurate small database for linear queries | Theorem | 71 / 75 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Lemma 4.3, Sampling bounds for linear queries | Lemma | 71 / 75 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Proposition 4.4, SmallDB error bound for fixed α | Theorem | 72 / 76 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 4.5, SmallDB optimized accuracy for normalized linear queries | Theorem | 73 / 77 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 4.6, SmallDB accuracy for un-normalized linear queries | Theorem | 73 / 77 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Definition 4.1, Shattering | Definition | 74 / 78 | **Covered.** `Cslib.MachineLearning.PACLearning.SetShatters` in pinned cslib (re-exported via [VCDimension.lean](../CslibFrontier/MachineLearning/PACLearning/VCDimension.lean)). |
| Definition 4.2, Vapnik–Chervonenkis (VC) dimension | Definition | 75 / 79 | **Covered.** `Cslib.MachineLearning.PACLearning.vcDim` and `Cslib.MachineLearning.PACLearning.evcDim` in [VCDimension.lean](../CslibFrontier/MachineLearning/PACLearning/VCDimension.lean). |
| Lemma 4.7, VC-DIM(Q) ≤ log card(Q) for finite Q | Lemma | 75 / 79 | **Covered.** Immediate composition of `Cslib.MachineLearning.OnlineLearning.MistakeBound.evcDim_le_littlestoneDim` ([VCDimension.lean](../CslibFrontier/MachineLearning/OnlineLearning/MistakeBound/VCDimension.lean)) and `Cslib.MachineLearning.OnlineLearning.MistakeBound.littlestoneDim_le_log_card` ([Halving.lean](../CslibFrontier/MachineLearning/OnlineLearning/MistakeBound/Halving.lean)). |
| Theorem 4.8, Small database existence via VC dimension | Theorem | 75 / 79 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 4.9, SmallDB accuracy bound via VC dimension | Theorem | 76 / 80 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Algorithm 5, The Multiplicative Weights (MW) update rule | Definition | 78 / 82 | **Not located.** General online experts MWU lives in [Hedge.lean](../CslibFrontier/MachineLearning/OnlineLearning/Hedge.lean), but the query-release histogram MW update rule over `∆(X)` is not yet formalized. |
| Theorem 4.10, MW update count bound for linear queries | Theorem | 78 / 82 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Proposition 4.11, KL potential nonnegativity and initial upper bound | Theorem | 80 / 84 | **Partial.** Nonnegativity of discrete KL divergence `Cslib.Probability.PMF.sum_mul_log_div_nonneg` and uniform-reference identity `Cslib.Probability.PMF.entropy_eq_logb_card_sub_klDiv` are proved in [Divergence.lean](../CslibFrontier/Probability/Divergence.lean), without the MW iterate potential sequence `Ψ_t`. |
| Lemma 4.12, Per-update KL potential drop | Lemma | 80 / 84 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 4.13, OnlineMW (via NumericSparse) is (ε, 0)-DP | Theorem | 82 / 86 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Algorithm 6, Online Multiplicative Weights Mechanism (via NumericSparse) | Definition | 83 / 87 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 4.14, OnlineMW accuracy for δ = 0 | Theorem | 84 / 88 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 4.15, OnlineMW accuracy for δ > 0 | Theorem | 85 / 89 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |

## Chapter 5: Generalizations

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| Definition 5.1, Data structure for a query class | Definition | 89 / 93 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Definition 5.2, α-net of data structures | Definition | 89 / 93 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Algorithm 7, The Net Mechanism | Definition | 90 / 94 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Proposition 5.1, Net mechanism is (ε, 0)-DP | Theorem | 90 / 94 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Proposition 5.2, Net mechanism accuracy bound | Theorem | 90 / 94 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Definition 5.3, Database update sequence | Definition | 92 / 96 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Definition 5.4, Database update algorithm | Definition | 92 / 96 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Definition 5.5, (F(ε), γ)-private distinguisher | Definition | 95 / 99 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Remark 5.1, Machine learning classification analogy for private distinguishers | Lemma | 95 / 99 | **Not reusable.** Informal expository remark comparing private distinguishers to agnostic binary classification; contains no formal statement. |
| Algorithm 8, The Iterative Construction (IC) mechanism | Definition | 97 / 101 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 5.3, IC mechanism privacy (pure and approximate) | Theorem | 97 / 101 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 5.4, IC mechanism accuracy with private distinguisher | Theorem | 98 / 102 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 5.5, Exponential mechanism as a private distinguisher | Theorem | 99 / 103 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 5.6, IC mechanism accuracy with exponential-mechanism distinguisher (parameterized by ε₀) | Theorem | 99 / 103 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 5.7, IC mechanism ε-DP and accuracy with exponential-mechanism distinguisher | Theorem | 99 / 103 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Definition 5.6, Median data structure | Definition | 100 / 104 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Algorithm 9, The Median Mechanism (MM) update rule | Definition | 101 / 105 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 5.8, Median mechanism update-count bound | Theorem | 101 / 105 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Remark 5.2, Substituting Theorem 4.2 α-net bound into Theorem 5.8 | Lemma | 102 / 106 | **Not reusable.** One-sentence prose cross-reference substituting the net-size bound of Theorem 4.2 into Theorem 5.8; no independent theorem. |
| Theorem 5.9, Trivial α-net size bound for any query class | Theorem | 102 / 106 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 5.10, IC mechanism with median update rule privacy and accuracy | Theorem | 103 / 107 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Algorithm 10, The Perceptron update rule | Definition | 103 / 107 | **Not located.** Classification Perceptron lives in [Perceptron.lean](../CslibFrontier/MachineLearning/OnlineLearning/MistakeBound/Perceptron.lean), but the query-release Perceptron database update rule is not formalized. |
| Theorem 5.11, Perceptron database update-count bound | Theorem | 104 / 108 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 5.12, IC mechanism with Perceptron update rule privacy and accuracy | Theorem | 105 / 109 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 5.13, OnlineIC is (ε, δ)-DP | Theorem | 106 / 110 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Algorithm 11, The Online Iterative Construction (OnlineIC) mechanism | Definition | 107 / 111 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 5.14, OnlineIC accuracy for δ = 0 | Theorem | 108 / 112 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 5.15, OnlineIC accuracy for δ > 0 | Theorem | 108 / 112 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Definition 5.7, α-approximate min-max strategy in a zero-sum game | Definition | 113 / 117 | **Partial.** Exact minimax/maximin optimality `Cslib.GameTheory.BimatrixGame.IsMinimaxOptimal` / `IsMaximinOptimal` ([ZeroSum.lean](../CslibFrontier/GameTheory/Bimatrix/ZeroSum.lean)) and MWU approximate minimax bounds `Cslib.MachineLearning.OnlineLearning.Experts.bestResponsePlay_approx_optimal` ([ZeroSum.lean](../CslibFrontier/MachineLearning/OnlineLearning/ZeroSum.lean)) exist, without a standalone `α`-approximate min-max strategy predicate. |
| Proposition 5.16, Value of the query release zero-sum game is 0 | Theorem | 114 / 118 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |

## Chapter 6: Boosting for Queries

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| Definition 6.1, (k, λ, η, β)-base synopsis generator | Definition | 119 / 123 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 6.1, Boosting for queries privacy and accuracy | Theorem | 124 / 128 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Lemma 6.2, Error fraction after T rounds of query boosting | Lemma | 126 / 130 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Claim 6.3, Potential weight decay Z_t ≤ exp(-η² t) card(Q) | Lemma | 127 / 131 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Lemma 6.4, Per-sample exponential-mechanism privacy in boosting | Lemma | 128 / 132 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Lemma 6.5, Empirical-vs-distributional query accuracy sampling bound | Lemma | 131 / 135 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 6.6, Base synopsis generator for arbitrary queries | Theorem | 133 / 137 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 6.7, Converting synopsis generators to fractional counting queries | Theorem | 135 / 139 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 6.8, Base synopsis generator for fractional linear queries | Theorem | 137 / 141 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 6.9, Restatement of Theorem 6.1 | Theorem | 138 / 142 | **Not reusable.** Verbatim restatement of Theorem 6.1 (explicitly titled 'Theorem 6.9 (Theorem 6.1)') after constructing the base synopsis generators; tracked at Theorem 6.1 to avoid double-counting. |

## Chapter 7: When Worst-Case Sensitivity is Atypical

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| Example 7.1, Choosing a statistical model | Lemma | 142 / 146 | **Not reusable.** Informal statistical-modeling motivation introducing subsample-and-aggregate without a formal mathematical statement. |
| Example 7.2, Significant features (LASSO) | Lemma | 143 / 147 | **Not reusable.** Informal applied-statistics scenario illustrating LASSO feature selection prior to local sensitivity; no formal theorem. |
| Definition 7.1, Local sensitivity | Definition | 144 / 148 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Algorithm 12, The Scale Algorithm (interquartile range) | Definition | 148 / 152 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 7.1, Algorithm Scale is (4ε, δ)-DP | Theorem | 149 / 153 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Definition 7.2, k-stability of a function on input x | Definition | 151 / 155 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Definition 7.3, Distance to instability | Definition | 151 / 155 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Algorithm 13, Adist (propose-test-release via distance to instability) | Definition | 151 / 155 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Proposition 7.2, Adist privacy and exactness on stable inputs | Theorem | 151 / 155 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Algorithm 14, Asamp (bootstrapping for subsampling-stable f) | Definition | 153 / 157 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 7.3, Asamp privacy and accuracy on subsampling-stable inputs | Theorem | 153 / 157 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Lemma 7.4, Stability of mode over random subsamples | Lemma | 154 / 158 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Example 7.3, The Raw Data Problem | Lemma | 156 / 160 | **Not reusable.** Informal policy/operational scenario about trusted human analysts following release instructions; no formal mathematical theorem. |

## Chapter 8: Lower Bounds and Separation Results

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| Definition 8.1, Blatantly non-private mechanism | Definition | 160 / 164 | **Partial.** Finite Hamming-distance reconstruction error bounds are proved in [Reconstruction.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Reconstruction.lean) and [RandomReconstruction.lean](../CslibFrontier/Privacy/DifferentialPrivacy/RandomReconstruction.lean), without defining an asymptotic `o(n)` predicate `BlatantlyNonPrivate`. |
| Theorem 8.1, Dinur–Nissim subset-sum reconstruction within 4E positions | Theorem | 160 / 164 | **Covered.** `Cslib.Privacy.hammingDist_le_of_subsetCountsWithin`, `Cslib.Privacy.reconstruct`, and `Cslib.Privacy.hammingDist_reconstruct_le` (plus privacy lower bounds `Cslib.Privacy.DifferentiallyPrivate.mul_card_sub_mul_le_of_subsetCountsWithin` and `Cslib.Privacy.DifferentiallyPrivate.card_mul_one_sub_le_of_subsetCountsWithin`) in [Reconstruction.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Reconstruction.lean). |
| Theorem 8.2, Dwork–McSherry–Talwar reconstruction from bn random ±1 queries | Theorem | 161 / 165 | **Covered (source corrected).** The printed error bound `(2 α / η)²` fails for small `α` (`Cslib.Privacy.exists_answersWithin_lt_hammingDist` in [RandomReconstruction.lean](../CslibFrontier/Privacy/DifferentialPrivacy/RandomReconstruction.lean) gives a counterexample whenever `η ≤ 1/5` and `2 α < η`). `Cslib.Privacy.toOuterMeasure_exists_le_hammingDist_reconstructSigned_le` proves the corrected bound `((⌊α⌋₊ + 1) / η)²`, and `Cslib.Privacy.toOuterMeasure_exists_lt_hammingDist_reconstructSigned_le_of_half_le` recovers the source constant for `α ≥ 1/2`. |
| Lemma 8.3, Anti-concentration of independent ±2 Bernoulli sums | Lemma | 162 / 166 | **Covered.** Proved via the sharper Erdős–Littlewood–Offord window bound `Cslib.Combinatorics.LittlewoodOfford.card_filter_sum_bool_Ico_le_two_pow_div_sqrt` in [LittlewoodOfford.lean](../CslibFrontier/Foundations/Combinatorics/LittlewoodOfford.lean) (used inside [RandomReconstruction.lean](../CslibFrontier/Privacy/DifferentialPrivacy/RandomReconstruction.lean)). |
| Lemma 8.4, Hardt–Talwar packing lemma | Lemma | 165 / 169 | **Covered.** `Cslib.Privacy.DifferentiallyPrivate.log_two_mul_le_of_hammingDist_le` (and general `Cslib.Privacy.DifferentiallyPrivate.card_mul_le`, `Cslib.Privacy.DifferentiallyPrivate.card_mul_le_of_hammingDist_le_of_pure`) in [Packing.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Packing.lean) in Hamming distance. |
| Corollary 8.5, Packing lower bound for L∞-separated queries | Theorem | 165 / 169 | **Covered.** Direct specialization of `Cslib.Privacy.DifferentiallyPrivate.log_two_mul_le_of_hammingDist_le` in [Packing.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Packing.lean) to disjoint `L∞` balls (instantiated via `Cslib.Privacy.accurateMarginals_eq_ball` and `Cslib.Privacy.disjoint_accurateMarginals_const`). |
| Claim 8.6, Informal restatement of Corollary 8.5 | Lemma | 166 / 170 | **Not reusable.** Explicitly titled 'Informal Restatement of Corollary 8.5'; purely expository paraphrase adding no mathematical content beyond Corollary 8.5. |
| Theorem 8.7, One-way marginals require n = Ω(k / ε) rows | Theorem | 166 / 170 | **Covered.** `Cslib.Privacy.DifferentiallyPrivate.two_pow_mul_le_of_oneWayMarginals` and `Cslib.Privacy.DifferentiallyPrivate.log_two_mul_le_of_oneWayMarginals` in [Packing.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Packing.lean). |
| Theorem 8.8, De's lower bound over a small universe | Theorem | 167 / 171 | **Covered.** `Cslib.Privacy.exists_symmetric_query_forall_exists_half_lt` (and packing form `Cslib.Privacy.exists_symmetric_query_two_pow_mul_le`) in [SmallUniverse.lean](../CslibFrontier/Privacy/DifferentialPrivacy/SmallUniverse.lean) for Hamming adjacency (`k ≥ 2`, `d ≥ 33`, `ε ≤ 1/18`, noise constant `1/1024`). |
| Claim 8.9, 1-Lipschitz extension L_S on separated histograms | Lemma | 167 / 171 | **Covered.** Generalized as McShane's symmetric Lipschitz extension `Cslib.Privacy.exists_symmetric_lipschitz_extension` (with `Cslib.Privacy.countExcess_le_add_hammingDist`) in [SmallUniverse.lean](../CslibFrontier/Privacy/DifferentialPrivacy/SmallUniverse.lean). |

## Chapter 9: Differential Privacy and Computational Complexity

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| Definition 9.1, (α, β, γ)-utility of a syntheticizer | Definition | 176 / 180 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Definition 9.2, (μ, α, β, γ, Q)-hard-to-syntheticize database distribution | Definition | 176 / 180 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 9.1, Hard-to-syntheticize distributions from one-way functions | Theorem | 182 / 186 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Definition 9.3, t-resilient traitor-tracing scheme | Definition | 183 / 187 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/` or `CslibFrontier/Crypto/`. |
| Definition 9.4, Computational differential privacy | Definition | 185 / 189 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 9.2, Ω(√n) error lower bound for n-party distributed DP bit-sum | Theorem | 186 / 190 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |

## Chapter 10: Differential Privacy and Mechanism Design

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| Definition 10.1, Expectation formulation of ε-differential privacy | Definition | 190 / 194 | **Partial.** `Cslib.Privacy.DifferentiallyPrivate.tsum_mul_le` in [Basic.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Basic.lean) proves the `[0, 1]`-valued expectation inequality as a consequence of Definition 2.4, rather than stating an unbounded-nonnegative expectation definition. |
| Definition 10.2, ε-approximate dominant strategy | Definition | 191 / 195 | **Partial.** Exact dominant strategies `Cslib.GameTheory.CostGame.IsDominantStrategy` and `ε`-strictly dominated strategies `Cslib.GameTheory.CostGame.IsEpsStrictlyDominated` live in [Dominance.lean](../CslibFrontier/GameTheory/Strategic/Dominance.lean), without the mechanism-design `ε`-approximate DSIC predicate. |
| Proposition 10.1, ε-DP implies 2ε-approximate dominant-strategy truthfulness | Theorem | 192 / 196 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/` or `CslibFrontier/GameTheory/`. |
| Definition 10.3, ε-approximate Nash equilibrium | Definition | 196 / 200 | **Covered.** `Cslib.GameTheory.CostGame.IsApproxMixedNash` and `Cslib.GameTheory.BimatrixGame.IsApproxNash` in [ApproxNash.lean](../CslibFrontier/GameTheory/Strategic/ApproxNash.lean). |
| Definition 10.4, Large-game mechanism design environment | Definition | 200 / 204 | **Not located.** Not yet formalized in `CslibFrontier/GameTheory/`. |
| Definition 10.5, Commitment mechanism M^P | Definition | 201 / 205 | **Not located.** Not yet formalized in `CslibFrontier/GameTheory/`. |
| Lemma 10.2, Strict truthfulness margin of the commitment mechanism | Lemma | 202 / 206 | **Not located.** Not yet formalized in `CslibFrontier/GameTheory/`. |
| Definition 10.6, Punishing exponential mechanism M_ε^P | Definition | 202 / 206 | **Not located.** Not yet formalized in `CslibFrontier/GameTheory/`. |
| Theorem 10.3, Strict truthfulness of the punishing exponential mechanism | Theorem | 202 / 206 | **Not located.** Not yet formalized in `CslibFrontier/GameTheory/`. |
| Theorem 10.4, Social welfare of the punishing exponential mechanism | Theorem | 203 / 207 | **Not located.** Not yet formalized in `CslibFrontier/GameTheory/`. |
| Theorem 10.5, Facility location instantiation of the punishing exponential mechanism | Theorem | 204 / 208 | **Not located.** Not yet formalized in `CslibFrontier/GameTheory/`. |

## Chapter 11: Differential Privacy and Machine Learning

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| Definition 11.1, Labeled example and learning problem distribution | Definition | 217 / 221 | **Covered.** `Cslib.MachineLearning.PACLearning.LabeledSample` and `Cslib.MachineLearning.PACLearning.ConceptClass` in pinned cslib (`Cslib/MachineLearning/PACLearning/Defs.lean`). |
| Definition 11.2, Error rate err(f, D) | Definition | 217 / 221 | **Covered.** `Cslib.MachineLearning.PACLearning.error` in pinned cslib (`Cslib/MachineLearning/PACLearning/Defs.lean`). |
| Definition 11.3, PAC-learning a concept class | Definition | 217 / 221 | **Partial.** Information-theoretic PAC learnability `Cslib.MachineLearning.PACLearning.IsPACLearnable` / `IsRPACLearnable` is defined in pinned cslib (`Cslib/MachineLearning/PACLearning/Defs.lean`), without the polynomial-in-`d` runtime/sample restriction. |
| Definition 11.4, Statistical query and SQ oracle | Definition | 218 / 222 | **Covered.** `Cslib.MachineLearning.StatisticalQuery.Query`, `Cslib.MachineLearning.StatisticalQuery.expect`, and `Cslib.MachineLearning.StatisticalQuery.valid` in [Basic.lean](../CslibFrontier/MachineLearning/StatisticalQuery/Basic.lean) (for `[-1, 1]`-valued queries, generalizing `[0, 1]`). |
| Definition 11.5, SQ-learning a concept class | Definition | 218 / 222 | **Partial.** `Cslib.MachineLearning.StatisticalQuery.Learns` in [Basic.lean](../CslibFrontier/MachineLearning/StatisticalQuery/Basic.lean) formalizes deterministic distribution-specific SQ learning with tolerance `τ` and error `ε`, without polynomial-in-`d` query/runtime bounds. |
| Remark 11.1, RWM is the Chapter 4 MW update rule in another guise | Lemma | 223 / 227 | **Not reusable.** Expository cross-reference remark noting Algorithm 15 coincides with Algorithm 5; no independent mathematical claim. |
| Algorithm 15, Multiplicative Weights / Randomized Weighted Majority (version 1) | Definition | 223 / 227 | **Partial.** Specializing `Cslib.MachineLearning.OnlineLearning.Experts.weight_zero`, `Cslib.MachineLearning.OnlineLearning.Experts.weight_succ`, and `Cslib.MachineLearning.OnlineLearning.Experts.prob` in [MultiplicativeUpdate.lean](../CslibFrontier/MachineLearning/OnlineLearning/MultiplicativeUpdate.lean) to `Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor` in [Hedge.lean](../CslibFrontier/MachineLearning/OnlineLearning/Hedge.lean) formalizes the unit-initialized weights, exponential update `exp(-η ℓ t i)`, and per-round normalized distribution, but does not construct a sampled action stream outputting actions `a₁, a₂, …`. |
| Theorem 11.1, RWM expected regret bound | Theorem | 224 / 228 | **Covered.** `Cslib.MachineLearning.OnlineLearning.Experts.hedge_regret_le` in [Hedge.lean](../CslibFrontier/MachineLearning/OnlineLearning/Hedge.lean) (proving total regret `≤ η T + ln(card ι) / η` for `abs(ℓ t i) ≤ 1` and `0 < η ≤ 1`, dividing by `T` gives `η + ln k / (η T)`). |
| Algorithm 16, RWM rephrased via the exponential mechanism | Definition | 225 / 229 | **Partial.** Both `Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor` ([Hedge.lean](../CslibFrontier/MachineLearning/OnlineLearning/Hedge.lean)) and `Cslib.Privacy.exponentialMechanism` ([ExponentialMechanism.lean](../CslibFrontier/Privacy/DifferentialPrivacy/ExponentialMechanism.lean)) exist separately, without the bridge equating them as an online mechanism. |
| Theorem 11.2, RWM(η) with η = ε / √(32 T ln(1/δ)) is (ε, δ)-DP | Theorem | 225 / 229 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 11.3, Expected regret of differentially private RWM | Theorem | 225 / 229 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 11.4, High-probability regret of differentially private RWM | Theorem | 226 / 230 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Algorithm 17, LinearLearner (differentially private online linear learner) | Definition | 228 / 232 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 11.5, LinearLearner is (ε, δ)-DP | Theorem | 228 / 232 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 11.6, Generalization accuracy of LinearLearner | Theorem | 228 / 232 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |

## Chapter 12: Additional Models

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| Definition 12.1, ε-local randomizer | Definition | 233 / 237 | **Partial.** Single-respondent `(ε, 0)`-privacy `DifferentiallyPrivate (fun _ _ => True) M ε 0` is used in `Cslib.Privacy.DifferentiallyPrivate.pi` ([Hamming.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Hamming.lean)) and `Cslib.Privacy.differentiallyPrivate_randomizedResponse` ([RandomizedResponse.lean](../CslibFrontier/Privacy/DifferentialPrivacy/RandomizedResponse.lean)), without a dedicated `LocalRandomizer` definition. |
| Definition 12.2, Local randomizer (LR) oracle | Definition | 233 / 237 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Definition 12.3, ε-local algorithm | Definition | 233 / 237 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Observation 12.1, ε-local algorithms are ε-DP | Lemma | 233 / 237 | **Partial.** The non-interactive product of independent per-row `ε`-local randomizers is proved `(ε, 0)`-DP by `Cslib.Privacy.DifferentiallyPrivate.pi` in [Hamming.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Hamming.lean); interactive multi-round LR-oracle composition per user is not formalized. |
| Definition 12.4, Statistical query and SQ oracle (restatement of Definition 11.4) | Definition | 234 / 238 | **Not reusable.** Verbatim duplicate restatement of Definition 11.4 (p. 218) repeated for self-containment in §12.1; tracked at Definition 11.4 to avoid double-counting. |
| Definition 12.5, SQ-learning (restatement of Definition 11.5) | Definition | 234 / 238 | **Not reusable.** Verbatim duplicate restatement of Definition 11.5 (p. 218) repeated for self-containment in §12.1; tracked at Definition 11.5 to avoid double-counting. |
| Definition 12.6, Operating in the SQ model | Definition | 234 / 238 | **Partial.** `Cslib.MachineLearning.StatisticalQuery.Algorithm` together with `OracleComp.IsQueryBounded` in [Basic.lean](../CslibFrontier/MachineLearning/StatisticalQuery/Basic.lean) captures query-bounded SQ algorithms for fixed tolerance `τ`. |
| Definition 12.7, PAC-learning (restatement of Definition 11.3) | Definition | 235 / 239 | **Not reusable.** Verbatim duplicate restatement of Definition 11.3 (p. 217) repeated in §12.1; tracked at Definition 11.3 to avoid double-counting. |
| Definition 12.8, X-adjacent data streams | Definition | 238 / 242 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Remark 12.1, Secret storage avoids pan-privacy impossibility | Lemma | 239 / 243 | **Not reusable.** Informal architectural prose remark noting that unobservable trusted memory simplifies pan-private streaming; no formal theorem. |
| Lemma 12.2, Concentration of sums of independent Laplace random variables | Lemma | 243 / 247 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/` or `CslibFrontier/Probability/`. |
| Corollary 12.3, High-probability two-sided tail of independent Laplace sums | Theorem | 244 / 248 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Corollary 12.4, Equal-scale independent Laplace sum tail | Theorem | 244 / 248 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 12.5, Single-intrusion pan-private continual counter | Theorem | 245 / 249 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 12.6, Ω(log T) lower bound for event-level continual counting | Theorem | 248 / 252 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 12.7, K-Projected Laplace mechanism is (ε, δ)-DP | Theorem | 249 / 253 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Algorithm 18, The K-Projected Laplace Mechanism (Project) | Definition | 250 / 254 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Theorem 12.8, Average-case ℓ₂ error of K-Projected Laplace mechanism | Theorem | 250 / 254 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |
| Lemma 12.9, Projection inequality for convex hull K | Lemma | 251 / 255 | **Not located.** Not yet formalized in `CslibFrontier/Privacy/`. |

## Chapter 13: Reflections

Concluding reflections on practical deployment and the differential privacy lens (printed pp. 254–259 / PDF pp. 258–263). Contains no numbered definitions, theorems, lemmas, or exercises.

## Appendix A: The Gaussian Mechanism

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| Theorem A.1, Gaussian mechanism is (ε, δ)-DP (restatement of Theorem 3.22) | Theorem | 261 / 265 | **Not reusable.** Verbatim restatement of Theorem 3.22 (p. 53) introducing its Appendix A proof; tracked at Theorem 3.22 to avoid double-counting. |

## Appendix B: Composition Theorems for (ε, δ)-DP

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| Theorem B.1, Two-fold adaptive (ε, δ)-DP composition | Theorem | 267 / 271 | **Covered.** `Cslib.Privacy.DifferentiallyPrivate.bind_pair` in [Composition.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Composition.lean) (proved more generally for distinct per-stage parameters `(ε₁, δ₁)` and `(ε₂, δ₂)`). |
| Corollary B.2, General k-fold adaptive (ε, δ)-DP composition | Theorem | 268 / 272 | **Covered.** `Cslib.Privacy.DifferentiallyPrivate.adaptiveComposition` in [Composition.lean](../CslibFrontier/Privacy/DifferentialPrivacy/Composition.lean) (proved more generally for per-round parameters `(ε i, δ i)`). |
