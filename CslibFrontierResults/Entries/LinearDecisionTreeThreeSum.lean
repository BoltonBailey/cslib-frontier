/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree

/-! # Fredman sorting, Zaslavsky sign patterns, and Grønlund–Pettie 3SUM / k-SUM decision trees -/

register_result "fredman-restricted-sorting-query-bound" where
  title := "Fredman sorting under a restricted permutation family Γ in ⌊log₂ |Γ|⌋ + 2(m - 1) \
    queries"
  topic := "query complexity"
  sources := [
    { paper := Fredman1976Sort,
      theorem := unverified,
      locator := unverified },
    { paper := GronlundPettie2018,
      theorem := "Lemma 2.1",
      locator := "arXiv:1404.0799v3, Section 2, p. 6" }
  ]
  theorems := [
    Cslib.Query.ThreeSum.eval_fredmanSort,
    Cslib.Query.ThreeSum.countQueries_fredmanSort_le
  ]
  review := .recorded
  reviewNote := "Checked GronlundPettie2018 arXiv:1404.0799v3 (SHA-256 ff52ba97, June 2, 2014, \
    Section 2 Lemma 2.1 p. 6); primary Fredman1976Sort TCS 1(4) PDF was not inspected on disk \
    (left unverified). Awaits independent PR review; not human review."
  scope := "Pure-ℕ dyadic-midpoint insertion sorting fredmanSort in FreeM (LinearSignQuery n \
    (r + r)) over any ordered abelian group G ([AddCommGroup G] [LinearOrder G] \
    [IsOrderedAddMonoid G]). Given m linear forms f : Fin m → LinearQuery n r and a finite \
    permutation family Γ containing the lexicographic tie-broken rank permutation lexRankPerm f x, \
    fredmanSort returns a sorted permutation of List.finRange m (eval_fredmanSort) using at most \
    Nat.log 2 Γ.card + 2 * (m - 1) ternary (2 * r)-linear sign queries \
    (countQueries_fredmanSort_le). Counts oracle sign queries only; decision-tree preprocessing \
    time is uncharged."

register_result "zaslavsky-ternary-hyperplane-sign-patterns" where
  title := "Zaslavsky ternary hyperplane-arrangement sign-pattern bound and linear-form sorting"
  topic := "combinatorics"
  sources := [
    { paper := Zaslavsky1975,
      theorem := unverified,
      locator := unverified },
    { paper := GronlundPettie2018,
      theorem := "Lemma 2.2 and Lemma 2.3",
      locator := "arXiv:1404.0799v3, Section 2, pp. 6–7" }
  ]
  theorems := [
    Cslib.Query.ThreeSum.zaslavskyCount_eq_sum,
    Cslib.Query.ThreeSum.zaslavskyCount_le_pow,
    Cslib.Query.ThreeSum.card_ternarySignPatterns_le,
    Cslib.Query.ThreeSum.card_realizableLexPerms_le,
    Cslib.Query.ThreeSum.countQueries_fredmanSort_realizable_le
  ]
  review := .recorded
  reviewNote := "Checked GronlundPettie2018 arXiv:1404.0799v3 (SHA-256 ff52ba97, June 2, 2014, \
    Section 2 Lemmas 2.2–2.3 pp. 6–7); primary Zaslavsky1975 Mem. AMS 1(154) and Buck1943 full \
    texts were not inspected on disk (left unverified). Awaits independent PR review; not human \
    review."
  scope := "Deletion–contraction bound over any strictly ordered field K without general-position \
    assumptions: m homogeneous linear forms in d variables realize at most zaslavskyCount m d = \
    ∑ j ≤ d, 2^j * Nat.choose m j ≤ (2 * m + 1)^d ternary sign patterns \
    (zaslavskyCount_eq_sum, zaslavskyCount_le_pow, card_ternarySignPatterns_le; historical \
    background: Buck 1943). Applied to pairwise differences of m linear forms supported on S, \
    bounds realized lexicographic rank permutations by zaslavskyCount (m.choose 2) S.card \
    (card_realizableLexPerms_le) and yields Fredman sorting in at most \
    2 * S.card * Nat.clog 2 (m + 1) + 2 * (m - 1) queries (countQueries_fredmanSort_realizable_le)."

register_result "gronlund-pettie-linear-decision-tree-3sum" where
  title := "Grønlund–Pettie deterministic 4-linear 3SUM decision trees"
  topic := "query complexity"
  sources := [
    { paper := GronlundPettie2018,
      theorem := "Theorem 1.1 (decision tree)",
      locator := "arXiv:1404.0799v3, §1.3 printed p. 5 (PDF p. 5), §4 printed pp. 8–9 (PDF \
        pp. 8–9)" }
  ]
  theorems := [
    Cslib.Query.ThreeSum.eval_realThreeSetSum4Linear,
    Cslib.Query.ThreeSum.countQueries_realThreeSetSum4Linear_le,
    Cslib.Query.ThreeSum.eval_realThreeSum4Linear,
    Cslib.Query.ThreeSum.eval_realThreeSum4Linear_int,
    Cslib.Query.ThreeSum.countQueries_realThreeSum4Linear_le
  ]
  corollaries := [
    Cslib.Query.ThreeSum.hasSolution_iff_hasDistinctThreeSum_real
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against GronlundPettie2018 \
    (https://arxiv.org/pdf/1404.0799v3.pdf, June 2, 2014, 24 pp., SHA-256 \
    ff52ba97124b2502670287372bbe4c1bc9e89251d8ead1d1a5f1e3bec54333a3: Section 1.3 Theorem 1.1 \
    printed p. 5 / PDF p. 5 and Section 4 printed pp. 8–9 / PDF pp. 8–9; published JACM 65(4) \
    Art. 22 pagination not inspected). Checked all five 4-linear 3SUM theorems and \
    hasSolution_iff_hasDistinctThreeSum_real."
  scope := "Deterministic ternary linear sign decision trees in FreeM (LinearSignQuery _ 4) with \
    certified L1 integer weight norm ≤ 4 for 3-set and distinct-position Real and \
    unrestricted-integer 3SUM in ≤ 24 * n^(3/2) * √(log₂(n + 2)) queries. Randomized decision \
    trees, ZeroTriangle, and subquadratic RAM running times are not included."

register_result "gronlund-pettie-linear-decision-tree-conv3sum" where
  title := "Grønlund–Pettie deterministic 4-linear Convolution-3SUM decision trees"
  topic := "query complexity"
  sources := [
    { paper := GronlundPettie2018,
      theorem := "Theorem 1.5 (deterministic decision tree)",
      locator := "arXiv:1404.0799v3, §1.3 printed p. 5 (PDF p. 5), §7 printed p. 20 (PDF p. 20)" }
  ]
  theorems := [
    Cslib.Query.ThreeSum.eval_realThreeArrayConv3Sum4Linear,
    Cslib.Query.ThreeSum.countQueries_realThreeArrayConv3Sum4Linear_le,
    Cslib.Query.ThreeSum.eval_realConv3Sum4Linear,
    Cslib.Query.ThreeSum.eval_realConv3Sum4Linear_int,
    Cslib.Query.ThreeSum.countQueries_realConv3Sum4Linear_le
  ]
  corollaries := [
    Cslib.Query.ThreeSum.convolution_iff_hasRealConvolution
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against GronlundPettie2018 \
    (https://arxiv.org/pdf/1404.0799v3.pdf, June 2, 2014, 24 pp., SHA-256 \
    ff52ba97124b2502670287372bbe4c1bc9e89251d8ead1d1a5f1e3bec54333a3: Section 1.3 Theorem 1.5 \
    printed p. 5 / PDF p. 5 and Section 7 printed p. 20 / PDF p. 20; published JACM 65(4) Art. 22 \
    pagination not inspected). Checked all five 4-linear Convolution-3SUM theorems and \
    convolution_iff_hasRealConvolution."
  scope := "Deterministic ternary linear sign decision trees in FreeM (LinearSignQuery _ 4) with \
    certified L1 integer weight norm ≤ 4 for 3-array and one-array Real and unrestricted-integer \
    Convolution-3SUM in ≤ 20 * n^(3/2) * √(log₂(n + 2)) queries. Randomized decision trees and \
    subquadratic RAM running times are not included."

register_result "gronlund-pettie-linear-decision-tree-ksum" where
  title := "Grønlund–Pettie deterministic k-SUM linear decision trees"
  topic := "query complexity"
  sources := [
    { paper := GronlundPettie2018,
      theorem := "Theorem 1.2 (k-SUM case)",
      locator := "arXiv:1404.0799v3, §1.2 p. 3, §1 p. 5, §6 p. 15" }
  ]
  theorems := [
    Cslib.Query.ThreeSum.eval_realEvenKSum,
    Cslib.Query.ThreeSum.countQueries_realEvenKSum_le,
    Cslib.Query.ThreeSum.eval_realOddKSum,
    Cslib.Query.ThreeSum.countQueries_realOddKSum_le
  ]
  review := .recorded
  reviewNote := "Checked GronlundPettie2018 arXiv:1404.0799v3 (SHA-256 ff52ba97, June 2, 2014: \
    §1.2 p. 3 for even k ≥ 4, Theorem 1.2 p. 5 and §6 p. 15 for odd (2k - 2)-linear k-SUM); \
    published JACM 65(4) Art. 22 pagination uninspected on disk. Awaits independent PR review; \
    not human review."
  scope := "Deterministic ternary linear sign decision trees in FreeM (LinearSignQuery _ s) with \
    certified L1 integer weight norm ≤ s: (1) (2k - 2)-linear odd k-SUM (k = 2r + 1 ≥ 3, r ≥ 1; \
    unit-coefficient k-SUM rather than arbitrary real-coefficient k-LDT of Theorem 1.2) in \
    ≤ (32 * r^2 + 24) * n^(k/2) * √(log₂(n + 2)) queries; (2) k-linear even k-SUM (k = 2r; \
    correctness for all r, query bound ≤ ((2r)^2 + 4r + 6) * n^r for r ≥ 2, while r = 1 makes \
    Θ(n log n) queries). Randomized decision trees and general real-coefficient k-LDT are not \
    included."
