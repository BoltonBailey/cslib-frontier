/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.MarkovChain.HardCore

/-!
# Collected results: hard-core model Glauber dynamics and path-coupling mixing
-/

register_result "markov-hardcore-glauber-mixing" where
  title := "Hard-core model Glauber dynamics: reversibility and rapid mixing via path coupling"
  topic := "probability"
  sources := [
    { paper := LevinPeres2017, theorem := "Theorem 5.9",
      locator := "2nd ed., Section 3.3.4, printed pp. 43–44 / PDF pp. 59–60; Exercise 3.2, \
        printed p. 45 / PDF p. 61; Section 5.4.2 Theorem 5.9, printed pp. 72–73 / PDF pp. 88–89; \
        Theorem 14.6, printed p. 203 / PDF p. 219; Corollary 14.8, printed p. 204 / PDF p. 220" }
  ]
  theorems := [
    Cslib.Probability.MarkovChain.mixingTime_glauberHardCore_le,
    Cslib.Probability.MarkovChain.distToStationary_glauberHardCore_le,
    Cslib.Probability.MarkovChain.isReversible_glauberHardCore
  ]
  corollaries := [
    Cslib.Probability.MarkovChain.isStationary_glauberHardCore,
    Cslib.Probability.MarkovChain.hardCorePartitionFn_one_eq_indepSetCount
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source check; 0 \
    human reviews; not human review) on 2026-12-23 at commit aac324fae6 against LevinPeres2017 \
    (https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf, 2nd ed., 461 PDF pp., offset +16, SHA-256 \
    9ef39f9467d9647ff3f5e8747b9ce24b7a90d13be2f8156fbd827b95b661a772: §3.3.4 printed pp. 43–44 / \
    PDF pp. 59–60, Exercise 3.2 printed p. 45 / PDF p. 61, §5.4.2 Theorem 5.9 printed pp. 72–73 / \
    PDF pp. 88–89, §14.2 Theorem 14.6 printed p. 203 / PDF p. 219 and Corollary 14.8 printed p. \
    204 / PDF p. 220). Checked all three hard-core Glauber dynamics theorems in \
    CslibFrontier.Probability.MarkovChain.HardCore (Δ * lam < 1 + lam, i.e., lam < (Δ - 1)⁻¹ for Δ \
    ≥ 2)."
  scope := "Any finite nonempty simple graph G on V with n = |V| vertices and maximum degree \
    Δ = G.maxDegree, and any fugacity lam ≥ 0 (including lam = 0). Defines hardCoreWeight, \
    hardCorePartitionFn, hardCoreGibbs, hardCoreUpdate, and glauberHardCore on the ambient space \
    V → Bool (including non-independent configurations, which carry Gibbs weight 0 and satisfy \
    detailed balance directly; valid independent sets are closed under hardCoreUpdate, so running \
    on V → Bool strengthens the mixing-time upper bound). Proves reversibility and stationarity \
    for all lam ≥ 0, Z(G, 1) = G.indepSetCount, the unconditional total-variation decay bound \
    d(t) ≤ (1 - (1 + lam - Δ * lam) / (1 + lam) / n) ^ t * n, and, under the Dobrushin / \
    path-coupling uniqueness condition Δ * lam < 1 + lam (equivalently lam < (Δ - 1)⁻¹ for Δ ≥ 2, \
    strictly stronger than tree uniqueness for Δ ≥ 3, and unconditional for Δ ≤ 1) and ε > 0, \
    t_mix(ε) ≤ ⌈((1 + lam) / (1 + lam - Δ * lam)) * n * (log n - log ε)⌉₊, matching Corollary \
    14.8 and correcting printed p. 72's unceiled formula. Non-algorithmic mathematical bound \
    (standard Lean axioms only)."
