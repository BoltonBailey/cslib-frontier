# Differential Privacy Guide (`CslibFrontier/Privacy/`)

Supplement to [AGENTS.md](../../AGENTS.md), [policy/statements.md](../../policy/statements.md),
[policy/taste.md](../../policy/taste.md), [Probability/AGENTS.md](../Probability/AGENTS.md), and
[canonical-spines.md](../../manual/canonical-spines.md#probability-cryptography-and-protocols).

## Canonical Spines

| Sub-area | Modules | Key APIs / Headline Results |
|---|---|---|
| Core $(\varepsilon, \delta)$-DP & adjacency | [Basic.lean](DifferentialPrivacy/Basic.lean), [Hamming.lean](DifferentialPrivacy/Hamming.lean), [Sensitivity.lean](DifferentialPrivacy/Sensitivity.lean) | `DifferentiallyPrivate`, `DifferentiallyPrivateWithValidBudget`, `iff_hockeyStick_le`, `HammingAdjacent`, `Sensitivity`, `PointwiseSensitivity` |
| Composition & Rényi DP | [Composition.lean](DifferentialPrivacy/Composition.lean), [AdvancedComposition.lean](DifferentialPrivacy/AdvancedComposition.lean), [Renyi.lean](DifferentialPrivacy/Renyi.lean), [PrivacyLoss.lean](DifferentialPrivacy/PrivacyLoss.lean) | `adaptiveComposition`, `RenyiDifferentiallyPrivate`, `RenyiDifferentiallyPrivate.differentiallyPrivate`, `RenyiDifferentiallyPrivate.adaptiveComposition` |
| Mechanisms | [Laplace.lean](DifferentialPrivacy/Laplace.lean), [DiscreteLaplace.lean](DifferentialPrivacy/DiscreteLaplace.lean), [Gaussian.lean](DifferentialPrivacy/Gaussian.lean), [ExponentialMechanism.lean](DifferentialPrivacy/ExponentialMechanism.lean), [RandomizedResponse.lean](DifferentialPrivacy/RandomizedResponse.lean), [AboveThreshold.lean](DifferentialPrivacy/AboveThreshold.lean) | `laplacePDF`, `exponentialMechanism`, `differentiallyPrivate_exponentialMechanism`, `differentiallyPrivate_randomizedResponseLaw` |
| Lower bounds & equivalences | [FingerprintingLowerBound.lean](DifferentialPrivacy/FingerprintingLowerBound.lean), [Packing.lean](DifferentialPrivacy/Packing.lean), [Histogram.lean](DifferentialPrivacy/Histogram.lean), [BayesianPrivacy.lean](DifferentialPrivacy/BayesianPrivacy.lean) | `sqrt_card_mul_le_of_oneWayMarginals_prob`, `HistogramAdjacent`, `differentiallyPrivate_of_closeTo_conditionalSnd` |

## Authoring, Layering & Hygiene

- **One privacy predicate, explicit adjacency:** State mechanisms over `D → PMF R` (or Mathlib
  `Measure` for continuous densities like `Laplace` / `Gaussian`) with an explicit adjacency
  relation `Adj` (`HammingAdjacent` or `HistogramAdjacent`). Never redefine local DP predicates.
- **Explicit valid-budget side-conditions:** State `0 ≤ ε` (`ε : ℝ`) and `δ < 1` (`δ : ℝ≥0∞` is
  already nonnegative by type), or bundle both via `DifferentiallyPrivateWithValidBudget`
  (`epsilon_nonneg`, `delta_lt_one`), to exclude the vacuous `δ ≥ 1` failure-probability regime.
- **Reuse `Probability/` divergences & tails:** Build Rényi, hockey-stick, and accuracy proofs on
  `CslibFrontier/Probability/` (`HockeyStick`, `Renyi`, `FDivergence`, `PMF`) rather than proving
  one-off `tsum`/`lintegral` lemmas inside `Privacy/`.
- **Tests:** Keep representative mechanism/lower-bound clients in
  [DifferentialPrivacy.lean](../../CslibFrontierTests/Privacy/DifferentialPrivacy.lean).

## Golden-Path Exemplars

- **Compact mechanism + accuracy proofs:**
  [ExponentialMechanism.lean](DifferentialPrivacy/ExponentialMechanism.lean) (mechanism, pure DP,
  and utility) and [Composition.lean](DifferentialPrivacy/Composition.lean) (product and adaptive
  composition).
- **Clean divergence bridge:** [Renyi.lean](DifferentialPrivacy/Renyi.lean) (Rényi DP closure,
  composition, and conversion to $(\varepsilon, \delta)$-DP).
