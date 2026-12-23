/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.MarkovChain.Matthews

/-!
# Collected results: Matthews' cover time upper and lower bounds
-/

register_result "markov-matthews-cover-time-bounds" where
  title := "Matthews' cover time upper and lower bounds for finite Markov chains"
  topic := "probability"
  sources := [
    { paper := LevinPeres2017,
      theorem := "Theorem 11.2 (Matthews' upper bound t_cov ≤ t_hit H_{n - 1}) and Proposition \
        11.4 (Matthews' subset lower bound t_cov ≥ max_{A ⊆ X} t_min^A H_{|A| - 1})",
      locator := "2nd ed. mcmt2e.pdf (UOregon, 461 pp., SHA-256 9ef39f94), §10.2 eq. (10.6) \
        printed p. 129 (PDF p. 145), §11.1 eq. (11.1) printed p. 150 (PDF p. 166), and §11.2 \
        Thm. 11.2 printed p. 151 (PDF p. 167) & Prop. 11.4 statement printed p. 151 (PDF p. 167), \
        proof printed p. 152 (PDF p. 168)" }
  ]
  theorems := [
    Cslib.Probability.MarkovChain.maxCoverTime_le_harmonic_mul_maxHittingTime,
    Cslib.Probability.MarkovChain.harmonic_mul_le_maxCoverTime,
    Cslib.Probability.MarkovChain.coverTime_le_harmonic_mul_maxHittingTime,
    Cslib.Probability.MarkovChain.harmonic_mul_le_coverTime
  ]
  corollaries := [
    Cslib.Probability.MarkovChain.visitTime_le_harmonic_card_erase_mul_maxHittingTime,
    Cslib.Probability.MarkovChain.harmonic_mul_le_visitTime
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source check; 0 \
    human reviews; not human review) on 2026-12-23 at commit aac324fae6 against LevinPeres2017 \
    (https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf, 2nd ed., 461 PDF pp., offset +16, SHA-256 \
    9ef39f9467d9647ff3f5e8747b9ce24b7a90d13be2f8156fbd827b95b661a772: §10.2 eq. (10.6) printed p. \
    129 / PDF p. 145; §11.1 eq. (11.1) printed p. 150 / PDF p. 166; §11.2 Theorem 11.2 printed p. \
    151 / PDF p. 167 and Proposition 11.4 statement printed p. 151 / PDF p. 167, proof printed p. \
    152 / PDF p. 168). Checked all four Matthews cover-time upper and subset lower bound theorems \
    in CslibFrontier.Probability.MarkovChain.Matthews."
  scope := "Arbitrary finite Markov chain P : MarkovChain V ([Fintype V] [DecidableEq V]) with \
    exact ℝ≥0∞-valued tail-sum hitting, visit, and cover times (hittingTime, visitTime, \
    coverTime, maxHittingTime, maxCoverTime) and Mathlib's harmonic. Generalizes Theorem 11.2 \
    and Proposition 11.4 unconditionally to ℝ≥0∞ without irreducibility, Nonempty V, |V| > 1, or \
    finiteness hypotheses, and states Proposition 11.4 universally over subsets A : Finset V \
    (equivalent to maximizing over A ⊆ V). Also registers the finite-set refinements."
