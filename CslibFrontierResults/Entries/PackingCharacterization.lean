/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.PackingCharacterization

/-!
# Collected results: Packing lower bounds and packing characterization of pure DP
-/

register_result "vadhan2016-packing-characterization" where
  title := "Packing lower bound for non-redundant counting queries and packing characterization of \
    pure-DP sample complexity"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 5.2 Theorems 5.14 and 5.15",
      locator := "August 9, 2016 tutorial manuscript, §5.2, printed pp. 42–45 (PDF pp. 43–46)" }
  ]
  theorems := [
    Cslib.Privacy.DifferentiallyPrivate.nonRedundant_pure_error_lower_bound,
    Cslib.Privacy.DifferentiallyPrivate.nonRedundant_approx_error_lower_bound,
    Cslib.Privacy.packingCharacterization_lower_bound,
    Cslib.Privacy.packingCharacterization_upper_bound
  ]
  corollaries := [
    Cslib.Privacy.DifferentiallyPrivate.card_mul_le_of_distinguishing,
    Cslib.Privacy.packingNumber_queryPolytope_lt_top,
    Cslib.Privacy.packingNumber_queryPolytope_le_one,
    Cslib.Privacy.DifferentiallyPrivate.shattered_card_le_of_accurate,
    Cslib.Privacy.exists_dataset_approx_mem_queryPolytope,
    Cslib.Privacy.DifferentiallyPrivate.card_mul_le_of_packing_approx,
    Cslib.Privacy.differentiallyPrivate_netExponentialMechanism,
    Cslib.Privacy.netExponentialMechanism_accuracy
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (checker tholop-source-20978; not human review) passed (SOURCE PASS) at commit \
    7808ce2a0c348cc0be796394090366f80c35f4c9 on 2026-12-22 UTC against Vadhan2016 August 9, 2016 \
    tutorial manuscript PDF (SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692), §5.2 Theorems 5.13–5.15 \
    (printed pp. 42–45 / PDF pp. 43–46) and §5.1.3 Prop. 5.11 (printed p. 39 / PDF p. 40); full \
    6-point check recorded in https://github.com/cslib-community/cslib-frontier/pull/20978."
  scope := "Discrete mechanisms M : (ι → X) → PMF (Q → ℝ) on fixed-size nonempty datasets ι → X \
    under HammingAdjacent, with natural logarithms (Real.log), non-asymptotic constants, and the \
    ℓ∞ sup-metric packing number Cslib.Metric.packingNumber (queryPolytope q) β on Q → ℝ. \
    Theorem 5.14 (nonRedundant_pure_error_lower_bound, nonRedundant_approx_error_lower_bound, \
    card_mul_le_of_distinguishing) covers nonempty finite X and arbitrary distinguishing \
    q : Q → X → Bool; \
    in the approximate-DP bound (0 < ε, 0 < δ.toReal), the exact geometric group-privacy sum \
    yields log (p (1 - exp (-ε)) / (2 δ.toReal)) / (2 ε |ι|), correcting Vadhan2016's ε-free \
    Ω(log (1 / δ) / (ε n)) term inherited from Theorem 5.13's missing m-factor on δ (which fails \
    when ε ≪ δ, e.g. under row subsampling at rate δ). Theorem 5.15 Part 1 \
    (packingCharacterization_lower_bound) holds for every β > 0, arbitrary nonempty universe X, \
    finite Q, nonempty finite ι, and ε ∈ (0, 1] at success probability 4 / 5, discharging the VC \
    sample-complexity step via reconstruction (shattered_card_le_of_accurate) and VC \
    ε-approximations (exists_dataset_approx_mem_queryPolytope, for arbitrary X and all γ > 0). \
    Theorem 5.15 Part 2 \
    (packingCharacterization_upper_bound) holds for every α > 0, γ > 0, nonempty universe X, \
    finite Q, nonempty finite ι, and ε > 0 using the explicit netExponentialMechanism over an \
    internal β-net of queryPolytope q (via Cslib.Metric.internalCoveringNumber_le_packingNumber); \
    computational sampling cost is not modeled."
