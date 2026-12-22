/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.StabilityHistogram

/-!
# Collected results: stability-based histograms
-/

register_result "vadhan2016-stability-histograms" where
  title := "Stability-based (thresholded) discrete-Laplace histograms with universe-independent \
    point-query accuracy"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Theorem 3.5 (stability-based histograms)",
      locator := "August 9, 2016 tutorial manuscript, §3.3, pp. 24–25 (PDF pp. 25–26)" }
  ]
  theorems := [
    Cslib.Privacy.differentiallyPrivate_stabilityHistogram,
    Cslib.Privacy.differentiallyPrivate_stabilityHistogram_rowCount,
    Cslib.Privacy.differentiallyPrivate_stabilityPointQueries,
    Cslib.Privacy.stabilityHistogram_accuracy,
    Cslib.Privacy.stabilityPointQueries_accuracy,
    Cslib.Privacy.stabilityPointQueries_accuracy_vadhan
  ]
  corollaries := [
    Cslib.Privacy.hockeyStick_thresholdedDiscreteLaplace_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check by \
    tholop-source-20470 at commit 629f50a0564dce552818c652bb85fb5c713c6b9f on PR #20470 \
    (audited PR commit 519d4057516f, PR head bc918063fd0d; \
    https://github.com/cslib-community/cslib-frontier/pull/20470#issuecomment-7965869725; \
    not human review): SOURCE PASS against Vadhan2016 (August 9, 2016 tutorial manuscript PDF, \
    SHA-256 f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692, §3.3 Theorem 3.5, \
    printed pp. 24–25 / PDF pp. 25–26, and §1.2–1.6 context); Springer 2017 published pagination \
    not inspected."
  scope := "Discrete-Laplace (PMF) version of [Vadhan2016, §3.3, Theorem 3.5] over arbitrary \
    finite universes [Fintype X] (corresponding to OpenDP's noise_threshold primitive). Releases \
    exact 0 on empty bins and perturbs populated bins with discreteLaplace noise truncated below \
    τ. Proves (ε, δ)-DP for all ε > 0 and δ > 0 under both HammingAdjacent and HistogramAdjacent \
    via independent two-coordinate hockey-stick composition, plus \
    universe-independent ℓ∞ accuracy depending only on the number of populated bins (≤ |ι|), \
    specializing to 7 * log (2 / δ) / (ε * |ι|) with failure probability ≤ δ whenever \
    0 < δ ≤ 1 / |ι| and 0 < ε ≤ log (2 / δ)."
