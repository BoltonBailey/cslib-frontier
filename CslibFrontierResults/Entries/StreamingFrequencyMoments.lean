/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.InformationDisjointness
import CslibFrontier.Computability.Communication.NIH.Disjointness
import CslibFrontier.Computability.Streaming.FrequencyMomentLowerBound

/-! # Information-statistics disjointness and frequency-moment streaming lower bounds -/

section

register_result "bjks-disjointness-information-complexity" where
  title := "Bar-Yossef–Jayram–Kumar–Sivakumar: linear information and communication complexity \
    lower bound for set disjointness"
  topic := "communication complexity"
  sources := [
    { paper := BarYossefJayramKumarSivakumar2004,
      theorem := "Theorem 5.6, Corollary 5.7, and Theorem 6.6",
      locator := "JCSS 68(4), 2004, Sec. 5–6, pp. 714–717" }
  ]
  theorems := [
    Cslib.Communication.and2_condExternalInfoCost_ge,
    Cslib.Communication.disjointness_condExternalInfoCost_ge,
    Cslib.Communication.disjointness_infoComplexity_ge,
    Cslib.Communication.disjointness_ecomplexityFun_ge
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check by up-srccheck-batch-c against BJKS 2004 \
    (JCSS 68(4), SHA-256 84e6e6f4); not human review."
  scope := "Public-coin two-party communication protocols (Cslib.Communication.PublicCoin) solving \
    n-bit set disjointness with worst-case error 0 ≤ ε ≤ 1 / 2 on Set.univ × Set.univ. Proves the \
    zero-additive-constant lower bound n * (√(1 - ε) - √ε)² / 4 for all n : ℕ on both conditional \
    external information cost under the collapsing distribution and canonical \
    PublicCoin.infoComplexity / PublicCoin.ecomplexityFun, via the sharp Jensen–Shannon vs. \
    squared Hellinger inequality (Lemma 6.2), Hellinger Cut-and-Paste (Lemmas 6.3–6.4), and \
    super-additivity of mutual information over independent coordinates."

register_result "jayram-nih-unique-disjointness" where
  title := "Bar-Yossef–Jayram–Kumar–Sivakumar and Jayram: Ω(n / t) multiparty NIH \
    unique-disjointness lower bound"
  topic := "communication complexity"
  sources := [
    { paper := BarYossefJayramKumarSivakumar2004,
      theorem := "Theorem 5.6, Corollary 5.7, and Theorem 7.1",
      locator := "JCSS 68(4), 2004, Sec. 5, pp. 714–715; Sec. 7, pp. 720–721" }
  ]
  theorems := [
    Cslib.Communication.NIH.hellingerSq_leafDist_le_four_mul_sum,
    Cslib.Communication.NIH.uniqueDisjoint_condExternalInfoCost_ge,
    Cslib.Communication.NIH.uniqueDisjoint_ecomplexity_ge,
    Cslib.Communication.NIH.le_depth_of_solves_uniqueDisjoint,
    Cslib.Communication.NIH.le_depth_of_solves_uniqueDisjoint_one_third,
    Cslib.Communication.NIH.disjointness_ecomplexityFun_ge,
    Cslib.Communication.NIH.le_depth_of_solves_disjointness_one_third
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check by up-srccheck-batch-c against BJKS 2004 \
    (JCSS 68(4), SHA-256 84e6e6f4); Jayram2009 (paywalled, credited in scope) omitted from \
    verified sources; not human review."
  scope := "Public-coin t-party number-in-hand protocols \
    (Cslib.Communication.ViewProtocol.PublicCoin with NIH.view) for t ≥ 2 solving t-party set \
    disjointness on UniqueDisjointDomain t n (and total Set.univ) with worst-case error \
    0 ≤ ε ≤ 1 / 2. Proves Jayram's [Jayram2009] linear star-vs-diagonal squared Hellinger \
    inequality h²(μ₀, μ₁) ≤ 4 * ∑ j, h²(μ₀, update μ₀ j (μ₁ j)) for all t : ℕ, sharpening BJKS \
    2004 Theorem 7.1's Ω(n / t²) bound to n * (√(1 - ε) - √ε)² / (4 * t) ≤ ecomplexity and \
    n ≤ 72 * t * c at error 1 / 3."

register_result "bjks-jayram-streaming-fk-lower-bound" where
  title := "Bar-Yossef–Jayram–Kumar–Sivakumar and Jayram: Ω(n^(1 - 2 / k) / p) streaming space \
    lower bound for frequency moments F_k (k ≥ 3)"
  topic := "space complexity"
  sources := [
    { paper := BarYossefJayramKumarSivakumar2004,
      theorem := "Theorem 3.1 and Theorem 7.1",
      locator := "JCSS 68(4), 2004, Sec. 3, pp. 708–709; Sec. 7, pp. 720–721" }
  ]
  theorems := [
    Cslib.Streaming.freqMoment_multiPass_space_lower_bound,
    Cslib.Streaming.freqMoment_multiPass_rpow_lower_bound,
    Cslib.Streaming.freqMoment_onePass_rpow_lower_bound
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check by up-srccheck-batch-c against BJKS 2004 \
    (JCSS 68(4), SHA-256 84e6e6f4); Jayram2009 (paywalled, credited in scope) omitted from \
    verified sources; not human review."
  scope := "Non-uniform randomized p-pass (MultiPass.Randomized) and one-pass \
    (Streaming.Randomized) streaming algorithms with free public randomness (distributions over \
    time- and pass-homogeneous deterministic algorithms) approximating freqMoment k (k ≥ 3) within \
    relative error 0 ≤ ε < 1 / 2 and failure probability ≤ 1 / 3 on streams of length ≤ 2 * n over \
    Fin n (n ≥ 4, p ≥ 1). Applies immediately with zero overhead to up-front / two-way-tape and \
    seed-charged algorithms, whereas reducing an online fresh-coin (per-item private-coin) p-pass \
    algorithm to MultiPass.Randomized by storing a (pass, pos) counter incurs \
    +⌈log₂ (p * (m + 1))⌉ bits of counter overhead (+⌈log₂ (m + 1)⌉ for p = 1; +⌈log₂ p⌉ for \
    pass-dependent steps), which can dominate n ^ (1 - 2 / k) / p when \
    p = Ω(n ^ (1 - 2 / k) / log n). Combines the BJKS 2004 Theorem 3.1 t-player p-pass NIH \
    reduction (NIH.ecomplexity_le_of_multiPass_spaceLE) with Jayram's [Jayram2009] Ω(n / t) \
    unique-disjointness bound at optimal player count t = ⌈(3 * n) ^ (1 / k)⌉ to prove \
    n ^ (1 - 2 / k) ≤ 864 * (p * b + 1) for p passes and n ^ (1 - 2 / k) ≤ 864 * (b + 1) for \
    one pass."

end
