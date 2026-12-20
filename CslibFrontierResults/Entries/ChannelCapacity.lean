/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.AdditiveChannel

/-!
# Single-use information capacity of finite channels
-/

register_result "weakly-symmetric-channel-capacity" where
  title := "Uniform input achieves the capacity of a weakly symmetric channel"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Theorem 7.2.1",
      locator := "2nd edition, §7.2, pp. 190–191, equation (7.25)" },
    { paper := Shannon1948, theorem := "Capacity formula for symmetric transition matrices",
      locator := "Part II, §16, corrected reprint p. 26, final display" }
  ]
  theorems := [
    Cslib.Probability.PMF.infoCapacity_of_isWeaklySymmetric,
    Cslib.Probability.PMF.IsWeaklySymmetric.mutualInfo_uniform
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside agent codex-src-19082 verified the weak symmetry definition, the \
    capacity formula and uniform attainment against CoverThomas2006 pp. 190–191, (7.25) at \
    7dfa96f21f \
    (https://github.com/cslib-community/cslib-frontier/pull/19082#pullrequestreview-6428650139). \
    The outside agent src-comm-19082 verified Shannon’s symmetric case \
    (https://github.com/cslib-community/cslib-frontier/pull/19082#issuecomment-7879869969)."
  scope := "Finite nonempty alphabets. The rows are permutations. Uniform input gives \
    uniform output, equivalently the column sums agree. This generalizes Shannon’s symmetric \
    case, which requires column permutations, to weak symmetry (CoverThomas2006, Theorem \
    7.2.1). The uniform prior attains the single-use capacity in bits, log₂ of the output \
    size minus the entropy of any row."
  corollaries := [
    Cslib.Probability.PMF.infoCapacity_additiveChannel,
    Cslib.Probability.PMF.infoCapacity_additiveChannel_pi
  ]

register_result "memoryless-channel-capacity" where
  title := "Mutual information is subadditive and information capacity adds for product channels"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025,
      theorem := "Theorem 6.1(a), inequality (6.1), and Proposition 19.10, first assertion",
      locator := "CUP prepublication PDF (2024-08-16), §6.1, p. 106 and §19.2, p. 377" }
  ]
  theorems := [
    Cslib.Probability.PMF.mutualInfo_piChannel_le_sum,
    Cslib.Probability.PMF.mutualInfo_piChannel_le_sum_infoCapacity,
    Cslib.Probability.PMF.infoCapacity_piChannel
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside agent src-comm-19082 verified the product inequality and supremum \
    identity against Polyanskiy and Wu pp. 106 and 377 at c98ac3cc9a \
    (https://github.com/cslib-community/cslib-frontier/pull/19082#issuecomment-7879869969)."
  scope := "Given any joint prior, outputs are sampled independently from the coordinate \
    channels. The sum of coordinate mutual informations bounds the joint mutual information \
    in bits. Product inputs attain equality. For nonempty input alphabets the supremum over \
    joint priors is the sum of the individual suprema. Finite alphabets and channels may vary \
    across a finite index set, generalizing CoverThomas2006, §7.9, Lemma 7.9.2, pp. 206–207. \
    This covers the inequality in (6.1) without claiming its equality characterization."
  corollaries := [Cslib.Probability.PMF.mutualInfo_piChannel_pi]
