/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Partition.Basis

/-!
# Collected results: basis partitions
-/

register_result "basis-partitions-generating-function" where
  title := "Generating function of basis partitions"
  topic := "combinatorics"
  sources := [
    { paper := Andrews2021, theorem := "Eq. (3.6)", locator := "§3, p. 76" },
    { paper := NolanSavageWilf1998, theorem := "Corollary 2, eq. (3)",
      locator := "authors' manuscript, §2, p. 4 (the summand for a fixed Durfee side)" }
  ]
  theorems := [Cslib.ForMathlib.Nat.Partition.hasSum_basisPartitions]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent reviewer-codex-edemaine checked Andrews (2021), eq. (3.6), \
    p. 76, in the journal version, and the definition and §2 of the Nolan–Savage–Wilf authors' \
    manuscript, against Nat.Partition.IsBasis and hasSum_basisPartitions at cb122e94d6. See \
    https://github.com/cslib-community/cslib-frontier/pull/11355#pullrequestreview-6207498701."
  scope := "Basis partitions as defined by Nolan, Savage and Wilf (§1): the successive ranks are \
    taken up to the side of the Durfee square, the size is least among all partitions with the \
    same rank vector, and the empty partition is a basis partition. The source writes the identity \
    as one of generating functions in q; the Lean statement is the coefficientwise identity \
    ∑ₙ B(n) Xⁿ = ∑_d X^(d²) ∏_{k=1}^{d} (1 + X^k) (1 - X^k)⁻¹ of formal power series over any \
    field, as a sum in the coefficientwise topology."

register_result "basis-partition-unique-minimum" where
  title := "Gupta: among the partitions with a given rank vector, exactly one has the least size"
  topic := "combinatorics"
  sources := [
    { paper := NolanSavageWilf1998, theorem := "Theorem 1 (Gupta)",
      locator := "authors' manuscript, §2, p. 2; existence of a partition for every rank vector \
        and the empty partition, §1, p. 2" }
  ]
  theorems := [Cslib.ForMathlib.Nat.Partition.existsUnique_isBasis]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent reviewer-codex-edemaine-11355 checked §2, p. 2, of the \
    Nolan–Savage–Wilf authors' manuscript, with the preceding paragraph, against \
    Nat.Partition.IsBasis, Nat.Partition.rankVector and existsUnique_isBasis at 9f8c940fd8. See \
    https://github.com/cslib-community/cslib-frontier/pull/11355#pullrequestreview-6208618470."
  scope := "Rank vectors and basis partitions as defined by Nolan, Savage and Wilf (§1): the \
    successive ranks are taken up to the side of the Durfee square, and a basis partition has \
    the least size among all partitions, of every size, with its rank vector. For every list of \
    integers there is exactly one partition, paired with its size, that has this rank vector and \
    is a basis partition; for the empty list it is the empty partition. Theorem 1 gives the \
    uniqueness of the least partition; the existence of a partition with each rank vector is \
    stated in §1."
