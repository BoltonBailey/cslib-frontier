/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplaceHistogram

/-!
# Collected results: discrete-Laplace histograms and counting-query release
-/

register_result "vadhan2016-discrete-laplace-histograms" where
  title := "Discrete-Laplace histogram privacy, point-query accuracy, and counting-query release"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 2.3 Proposition 2.8 and Theorem 2.9",
      locator := "August 9, 2016 tutorial manuscript, §2.3, printed pp. 19–20 (PDF pp. 20–21)" }
  ]
  theorems := [
    Cslib.Privacy.differentiallyPrivate_discreteLaplacePointQueries,
    Cslib.Privacy.discreteLaplacePointQueries_accuracy,
    Cslib.Privacy.differentiallyPrivate_discreteLaplaceCountingQueries,
    Cslib.Privacy.discreteLaplaceCountingQueries_accuracy,
    Cslib.Privacy.discreteLaplaceCountingQueries_accuracy_sqrt
  ]
  corollaries := [
    Cslib.Privacy.tsum_twoSidedGeometric_mul_exp,
    Cslib.Privacy.discreteLaplace_mgf_le_inv,
    Cslib.Privacy.discreteLaplace_mgf_le_exp,
    Cslib.Privacy.piFintype_discreteLaplace_abs_sum_gt_le,
    Cslib.Privacy.differentiallyPrivate_discreteLaplaceHistogram,
    Cslib.Privacy.differentiallyPrivate_discreteLaplaceHistogram_rowCount,
    Cslib.Privacy.discreteLaplaceHistogram_accuracy,
    Cslib.Privacy.discreteLaplaceHistogramQueries_accuracy
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check by \
    tholop-source-18189 at commit 7e1b1bafa88ff41e5f7cca380421f212bbc7d4bb on PR #18189 \
    (audited PR commit 3a63d23b7070, PR head 7ec0c10ddf17; \
    https://github.com/cslib-community/cslib-frontier/pull/18189#issuecomment-7965854361; \
    not human review): SOURCE PASS against Salil Vadhan, The Complexity of Differential Privacy, \
    August 9, 2016 tutorial manuscript PDF (SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692), §1.2–1.5 (printed pp. \
    4–8 / PDF pp. 5–9) and §2.3 Proposition 2.8, Theorem 2.9, and footnote 4 (printed pp. 19–20 \
    / PDF pp. 20–21), opening discreteLaplaceHistogram, discreteLaplacePointQueries, \
    discreteLaplaceHistogramQueries, discreteLaplaceCountingQueries, twoSidedGeometric, \
    discreteLaplace, Histogram, HistogramAdjacent, histogramL1Dist, rowCount, HammingAdjacent, \
    DifferentiallyPrivate, and Probability.PMF.piFintype; Springer 2017 published pagination \
    unchecked."
  scope := "Discrete mechanisms on PMF using discreteLaplace (instead of continuous Lap(2/(ε n)) \
    in Vadhan2016 §2.3). Under add/remove HistogramAdjacent, adding independent discreteLaplace \
    (1 / ε) per bin is (ε, 0)-DP; under row-replacement HammingAdjacent via rowCount, adding \
    independent discreteLaplace (2 / ε) per bin and dividing by n = |ι| is (ε, 0)-DP with \
    simultaneous point-query error at most 2 log (2 |X| / β) / (ε n) (Proposition 2.8). For \
    arbitrary finite families q : Q → X → ℝ with |q j y| ≤ 1 and L = log (2 |Q| / β), \
    post-processing the noisy histogram is (ε, 0)-DP and achieves the unconditional Bernstein \
    error (2 / (ε n)) · (√(8 |X| L) + 4 L) via the discrete Laplace MGF upper bound \
    (1 - (t λ)²)⁻¹ (equality at λ = 0), simplifying to 14 √(|X| · L) / (ε n) in the regime \
    L ≤ |X| (conditional discrete analogue of Theorem 2.9; the Boolean-set cardinality bridge \
    without injectivity is deferred to a follow-up PR)."
