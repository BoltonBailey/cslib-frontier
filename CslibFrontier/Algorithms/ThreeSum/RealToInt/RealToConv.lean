/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv.ComposedPopHash
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv.ConvBridge
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv.ModeledReduction
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv.ScaleSeparation

/-!
# Supporting Components for Real 3SUM to Real Convolution 3SUM (§4)

Public barrel re-exporting the supporting set-based decomposition, probabilistic-counting, and
algebraic exponent-inequality components for Section 4 of [FischerPolakSchmidt2026] (pp. 20–24;
computational model §1.1, p. 3; input conventions §2.2, p. 9; not a comparison-addition or Real-RAM
machine decider or certified running time):

* `CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv.ConvBridge`: finite-set Real 3SUM
  (`HasFinsetThreeSum`) and bidirectional exact equivalences between symmetric `[-M, M]`
  convolution 3SUM (`HasSymmThreeRealConv`, `HasSymmRealConv`), canonical three-array convolution
  (`HasThreeArrayConvolution`), and canonical one-array convolution (`HasRealConvolution`).
* `CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv.ScaleSeparation`: Definition 4.2
  modeled instances (`RealModeling`), greedy width-`Δ` covers (`densePts`, `denseCoverSet`,
  `greedyStarts`, `card_greedyStarts_mul_le`), minimum-width windows (`minWidthWindow`,
  `minWidthWindow_spec`), and a step of Lemma 4.3 scale separation
  (`ModeledInstance`, `greedyModeling`, `case1Candidates`, `goodScaleLevel`, `ModeledDecomp`,
  `modeledDecomp`, `modeledDecomp_spec`).
* `CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv.ComposedPopHash`: composed popular +
  linear hash (`ComposedPopHash`, shared with §5 Lemmas 5.7–5.8), range, `1 / (27 * 25 ^ 3)`
  completeness, `≤ 50 / m` false-positive bound, and expected bucket load bound.
* `CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv.ModeledReduction`: a step of Lemma 4.4
  modeled hashing (`unpopPairsOf`, `popSetOf`, `modeledPopHashBound`, `ModeledConvReduction`,
  `exists_modeled_conv_reduction_of_pop`, `exists_modeled_conv_reduction`), good-bucket lowering
  (`goodBucketSeq`, `goodBuckets_to_realConv`), and supporting §4 exponent inequalities
  (`realToConv_exponent_transfer`).

## References

* [N. Fischer, A. Polak, and J. Schmidt, *3SUM Is Really Hard: A Real-to-Integer
  Reduction*][FischerPolakSchmidt2026], §1.1 (p. 3), §2.2 (p. 9), and §4 (Definition 4.2,
  Lemmas 4.3–4.4, Theorem 4.1, pp. 20–24).
-/
