/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.MarkovChain.MixingLowerBound
import CslibFrontier.Probability.StatisticalDistance.DistinguishingStatistic

/-!
# Collected results: bottleneck-ratio mixing and distinguishing-statistic total-variation bounds
-/

register_result "markov-bottleneck-ratio-mixing-lower-bound" where
  title := "Bottleneck-ratio (conductance) lower bound on Markov-chain mixing time"
  topic := "probability"
  sources := [
    { paper := LevinPeres2017, theorem := "Theorem 7.4",
      locator := "2nd ed., Section 7.2, printed p. 90 / PDF p. 106" }
  ]
  theorems := [
    Cslib.Probability.MarkovChain.IsStationary.one_div_four_mul_conductance_le_mixingTime
  ]
  corollaries := [
    Cslib.Probability.MarkovChain.IsStationary.div_conductance_le_mixingTime,
    Cslib.Probability.MarkovChain.IsStationary.mixingTime_eq_top_of_conductance_eq_zero
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source check; 0 \
    human reviews; not human review) on 2026-12-23 at commit aac324fae6 against LevinPeres2017 \
    (https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf, 2nd ed., 461 PDF pp., offset +16, SHA-256 \
    9ef39f9467d9647ff3f5e8747b9ce24b7a90d13be2f8156fbd827b95b661a772: §7.2 Theorem 7.4 printed p. \
    90 / PDF p. 106). Checked IsStationary.one_div_four_mul_conductance_le_mixingTime and \
    conductance/mixingTime definitions in CslibFrontier.Probability.MarkovChain.MixingLowerBound \
    (1 / (4 * Φ_*) at ε = 1/4, with general-ε corollary (1/2 - ε) / Φ_*)."
  scope := "Any finite discrete-time Markov chain P : MarkovChain S with stationary distribution \
    π : PMF S (P.IsStationary π), without requiring reversibility or strict positivity of π. Uses \
    Cslib.Probability.MarkovChain.conductance Φ_* (infimum of Q(A, Aᶜ) / π(A) over cuts with \
    0 < π(A) ≤ 1 / 2) and mixingTime P π ε : ℕ∞. Matches Levin–Peres Theorem 7.4: when 0 < Φ_*, \
    any t : ℕ with P.mixingTime π (1 / 4) ≤ t satisfies 1 / (4 Φ_*) ≤ t; as corollaries, \
    div_conductance_le_mixingTime gives the library's general-ε generalization \
    (1 / 2 - ε) / Φ_* ≤ t derived from d(t) ≥ 1 - t Φ(A) - π(A) inside the proof of Theorem \
    7.4, and mixingTime_eq_top_of_conductance_eq_zero certifies t_mix(ε) = ⊤ for \
    ε < 1 / 2 when π.support.Nontrivial and Φ_* = 0. Non-algorithmic mathematical inequality \
    (standard Lean axioms only; no running-time claim)."

register_result "distinguishing-statistic-sharpened-tv-bound" where
  title := "Sharpened distinguishing-statistic lower bound on total-variation distance"
  topic := "probability"
  sources := [
    { paper := LevinPeres2017, theorem := "Proposition 7.12*",
      locator := "2nd ed., Section 7.3, statement printed p. 94 / PDF p. 110 (proof printed \
        pp. 94–95 / PDF pp. 110–111)" }
  ]
  theorems := [
    Cslib.Probability.PMF.one_sub_four_div_four_add_sq_le_dist
  ]
  corollaries := [
    Cslib.Probability.PMF.one_sub_dist_mul_sq_sub_expect_le
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source check; 0 \
    human reviews; not human review) on 2026-12-23 at commit aac324fae6 against LevinPeres2017 \
    (https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf, 2nd ed., 461 PDF pp., offset +16, SHA-256 \
    9ef39f9467d9647ff3f5e8747b9ce24b7a90d13be2f8156fbd827b95b661a772: §7.3 Proposition 7.12* \
    statement printed p. 94 / PDF p. 110, proof printed pp. 94–95 / PDF pp. 110–111; Proposition \
    7.9, Lemma 7.10, and Remark 7.11 printed p. 93 / PDF p. 109). Checked \
    one_sub_four_div_four_add_sq_le_dist in \
    CslibFrontier.Probability.StatisticalDistance.DistinguishingStatistic."
  scope := "Any two distributions μ ν : PMF α on a finite type α, any real statistic f : α → ℝ, \
    and parameters σ > 0, r ≥ 0 satisfying (Var_μ(f) + Var_ν(f)) / 2 ≤ σ² and \
    |E_μ[f] - E_ν[f]| ≥ r σ (replacing equality on σ² by an upper bound strictly generalizes the \
    textbook statement; the explicit σ > 0 side condition avoids the degenerate σ = 0, E_μ = E_ν \
    case while the unconditional division-free lemma one_sub_dist_mul_sq_sub_expect_le holds \
    for all μ, ν, f). Concludes 1 - 4 / (4 + r²) ≤ dist μ ν in cslib's total-variation metric \
    (max_A |μ(A) - ν(A)|). Strictly subsumes Proposition 7.9 (Section 7.3, printed p. 93 / PDF \
    p. 109), which assumes max{Var_μ(f), Var_ν(f)} ≤ σ² and concludes the weaker bound \
    1 - 8 / r² ≤ dist μ ν. Callers projecting a Markov chain combine \
    one_sub_four_div_four_add_sq_le_dist with Cslib.Probability.PMF.dist_map_le \
    ([LevinPeres2017], Section 7.3, Lemma 7.10, printed p. 93 / PDF p. 109) and \
    Cslib.Probability.MarkovChain.dist_le_distToStationary (Remark 7.11). Non-algorithmic \
    (standard Lean axioms only)."
