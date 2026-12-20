/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Partition.Andrews

/-!
# Collected results: Andrews' conjecture on 3-regular and basis partitions
-/

register_result "andrews-conjecture-basis-partitions" where
  title := "Andrews' conjecture: partitions with no part divisible by 3 are at least as many as \
    basis partitions, and more for n > 3"
  topic := "combinatorics"
  sources := [
    { paper := Andrews2021, theorem := "Conjecture", locator := "§6, p. 80" }
  ]
  theorems := [Cslib.ForMathlib.Nat.Partition.andrewsConjecture]
  corollaries := [Cslib.ForMathlib.Nat.Partition.card_basisPartitions_le_card_restricted,
    Cslib.ForMathlib.Nat.Partition.card_basisPartitions_lt_card_restricted]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent reviewer-codex-edemaine checked the statement \
    Nat.Partition.AndrewsConjecture against Andrews (2021), §6, p. 80, in the journal version, at \
    cb122e94d6. See \
    https://github.com/cslib-community/cslib-frontier/pull/11355#pullrequestreview-6207498701. \
    That check covered the statement, not the proof."
  scope := "For every n, B(n) ≤ p₃(n), with strict inequality for n > 3, where p₃(n) is \
    #(Nat.Partition.restricted n (¬ 3 ∣ ·)) and B(n) is the number of basis partitions of n in the \
    sense of Nolan, Savage and Wilf. Andrews states this as a conjecture without proof; the proof \
    is original to this library: a kernel computation for n < 10⁴, and for n ≥ 10⁴ an explicit \
    lower bound for p₃(n) and an explicit upper bound for B(n)."
