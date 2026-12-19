/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module  -- shake: keep-all
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.ThresholdTop.AverageCase
public import CslibFrontier.Computability.Circuit.Frontier.ThresholdTop.HalfspaceComb
public import CslibFrontier.Computability.Circuit.Frontier.ThresholdTop.SingleCut

/-!
# Frontier lower bounds for circuits with unbounded-weight threshold tops

Umbrella module re-exporting the frontier lower bounds for bounded-fan-in programs topped with
arbitrary-real-weight linear threshold units (`ThresholdTop`) and adaptive wire-threshold decision
trees:

* `ThresholdTop.HalfspaceComb`: two-party halfspace combinations (`IsHalfspaceComb`), order-rank
  compression (`card_isHalfspaceComb_le`), `HalfspaceCombBias`, median transfer
  (`RectangleBias.halfspaceCombBias`), counting witnesses (`exists_halfspaceCombBias`,
  `exists_halfspaceCombBias_family`), and `ThresholdTop` / `ThresholdTop.eval`.
* `ThresholdTop.AverageCase`: realized-edge peeling, `4.575972 n` median-switched average-case
  bounds (`eventually_agreement_thresholdTop_le_switched`), and quartic witnesses against linearly
  many thresholds (`exists_quartic_agreement_thresholdTop_le`).
* `ThresholdTop.SingleCut`: single-cut sign-rank (`signRank_thresholdTop_le`), adaptive threshold
  decision-tree cut-rank bounds (`two_pow_cutRank_le_of_thresholdTree_quadForm`), and inner-gate
  lower bounds on quadratic forms and `hardForm` (`eventually_lt_innerSize_thresholdTree_hardForm`,
  `eventually_lt_innerSize_thresholdTop_hardForm`).

## References

* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002]
* [S. Gaspers, *Path Decompositions of Sparse Graphs via Gaussian Sweeps and Faster
  Exponential Algorithms*][Gaspers2026]
* [A. A. Sherstov, P. Wu, *Near-Optimal Lower Bounds on the Threshold Degree and Sign-Rank of
  AC⁰*][SherstovWu2019]
-/
