/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.MaxInfluence

/-!
# The maximum influence of an unbiased Boolean function
-/

register_result "odonnell-unbiased-max-influence" where
  title := "Unbiased Boolean functions: MaxInf ≥ 1/n, I[f] ≥ 2 − n MaxInf², and MaxInf ≥ 2/n − 4/n²"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.29",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 63" }
  ]
  theorems := [
    Cslib.BitString.exists_one_div_card_le_influence_of_expect_eq_zero,
    Cslib.BitString.two_sub_card_mul_sq_le_totalInfluence_of_expect_eq_zero,
    Cslib.BitString.exists_two_div_card_sub_four_div_card_sq_le_influence_of_expect_eq_zero,
    Cslib.BitString.two_mul_expect_sub_expect_sq_sub_levelWeight_one_le_totalInfluence
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by \
    codex-edemaine-source-20818 against O'Donnell (arXiv:2105.10386v1, §2.6, p. 63), \
    covering Exercise 2.29(a) and (b), the hint, and the final deduction: \
    https://github.com/cslib-community/cslib-frontier/pull/20818#issuecomment-7959044795"
  scope := "For every Boolean function f on a finite cube with n coordinates, read as signs, \
    with E[f] = 0: (a) some coordinate has Infᵢ[f] ≥ 1/n; (b) if every influence is at most M \
    then I[f] ≥ 2 − n M², so I[f] ≥ 2 − n MaxInf[f]²; and some coordinate has \
    Infᵢ[f] ≥ 2/n − 4/n². MaxInf[f] is expressed by an existential coordinate or by a bound on \
    every influence. The hint I[f] ≥ W¹[f] + 2(1 − W¹[f]) is proved for every real function as \
    I[f] ≥ 2 Var[f] − W¹[f]. No coordinate is assumed, since an unbiased function has one."
