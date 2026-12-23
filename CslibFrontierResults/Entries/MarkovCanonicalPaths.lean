/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.MarkovChain.CanonicalPaths

/-!
# Collected results: Dirichlet comparison, canonical paths, and multicommodity flows
-/

register_result "markov-dirichlet-comparison-canonical-paths" where
  title := "Dirichlet comparison, canonical paths, multicommodity flows, and lazy mixing-time \
    bounds for finite Markov chains"
  topic := "probability"
  sources := [
    { paper := LevinPeres2017,
      theorem := "Lemma 13.18, Remark 13.19, Theorem 13.20, Corollary 13.21, Corollary 13.23, and \
        Theorem 12.4",
      locator := "2nd ed., Section 12.2 Theorem 12.4 printed p. 163 / PDF p. 179; Section 13.3 \
        Lemma 13.18 and Remark 13.19 printed p. 187 / PDF p. 203; Section 13.4 Theorem 13.20 \
        and Corollary 13.21 printed p. 188 / PDF p. 204, Corollary 13.23 printed p. 190 / PDF \
        p. 206" }
  ]
  theorems := [
    Cslib.Probability.MarkovChain.spectralGap_le_mul_of_dirichletForm_le,
    Cslib.Probability.MarkovChain.spectralGap_le_of_pointwise_edge_le,
    Cslib.Probability.MarkovChain.spectralGap_comparison_of_randomized_paths,
    Cslib.Probability.MarkovChain.spectralGap_comparison_of_paths,
    Cslib.Probability.MarkovChain.spectralGap_comparison_of_unweighted_paths,
    Cslib.Probability.MarkovChain.inv_congestion_le_spectralGap,
    Cslib.Probability.MarkovChain.inv_unweighted_congestion_le_spectralGap,
    Cslib.Probability.MarkovChain.inv_conductanceWeighted_congestion_le_spectralGap,
    Cslib.Probability.MarkovChain.inv_flowCongestion_le_spectralGap,
    Cslib.Probability.MarkovChain.IsReversible.mixingTime_lazy_le_of_canonicalPaths
  ]
  corollaries := [
    Cslib.Probability.MarkovChain.dirichletForm_le_of_pointwise_edge_le,
    Cslib.Probability.MarkovChain.dirichletForm_le_of_randomized_paths,
    Cslib.Probability.MarkovChain.dirichletForm_le_of_weighted_paths,
    Cslib.Probability.MarkovChain.variance_le_congestion_mul_dirichletForm
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source check; 0 \
    human reviews; not human review) on 2026-12-23 at commit aac324fae6 against LevinPeres2017 \
    (https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf, 2nd ed., 461 PDF pp., offset +16, SHA-256 \
    9ef39f9467d9647ff3f5e8747b9ce24b7a90d13be2f8156fbd827b95b661a772: §12.2 Theorem 12.4 printed \
    p. 163 / PDF p. 179; §13.3 Lemma 13.18 & Remark 13.19 printed p. 187 / PDF p. 203; §13.4 \
    Theorem 13.20 & Corollary 13.21 printed p. 188 / PDF p. 204, Corollary 13.23 printed p. 190 / \
    PDF p. 206). Checked all ten Dirichlet comparison, canonical-path, flow congestion, and lazy \
    mixing-time theorems in CslibFrontier.Probability.MarkovChain.CanonicalPaths."
  scope := "Any finite discrete-time Markov chains P, P' : MarkovChain S with reference \
    distributions π, π' : PMF S allowing zero-mass states (requiring only π.support.Nontrivial \
    for spectral-gap comparisons and positive edge weights/conductances only on traversed edges; \
    reversibility is assumed only for IsReversible.mixingTime_lazy_le_of_canonicalPaths). \
    spectralGap_le_mul_of_dirichletForm_le and spectralGap_le_of_pointwise_edge_le match \
    Levin–Peres Lemma 13.18 and Remark 13.19 (dropping reversibility and positivity). \
    Levin–Peres Theorem 13.20 / (13.15), Corollary 13.21, and Corollary 13.23 state only the \
    unweighted (w ≡ 1) simple-path bounds; spectralGap_comparison_of_unweighted_paths and \
    inv_unweighted_congestion_le_spectralGap state the unit-weight (w ≡ 1) bounds (extending \
    simple paths to directed walks with edge multiplicities count), while pathCongestion, \
    flowCongestion, spectralGap_comparison_of_paths, spectralGap_comparison_of_randomized_paths, \
    inv_congestion_le_spectralGap, and inv_flowCongestion_le_spectralGap generalize them to \
    arbitrary positive edge weights w and directed walks (after Diaconis–Saloff-Coste 1993, \
    Diaconis–Stroock 1991, and Sinclair 1992). inv_conductanceWeighted_congestion_le_spectralGap \
    specializes the weighted canonical-paths bound to inverse-conductance weights \
    w(e) = (π(e.1) P(e.1, e.2))⁻¹ (Diaconis–Stroock 1991, not stated in Levin–Peres Section \
    13.4). IsReversible.mixingTime_lazy_le_of_canonicalPaths combines the weighted canonical-paths \
    spectral-gap lower bound with Levin–Peres Theorem 12.4 to bound P.lazy.mixingTime π ε ≤ \
    ⌈2 A ((1 / 2) log(1 / π_min) + log(1 / (2 ε)))⌉₊ for 0 < π_min ≤ π(x) and 0 < ε. Standard \
    Lean axioms only."
