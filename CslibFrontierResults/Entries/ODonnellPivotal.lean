/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.Pivotal

/-!
# Directed pivotality and the variance bound for individual influences
-/

register_result "odonnell-directed-pivotality" where
  title := "Counting pivotal coordinates from one side of the Boolean cube cut"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.10",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 61" }
  ]
  theorems := [
    Cslib.BitString.influence_signVal_eq_two_mul_expect_pivotal,
    Cslib.BitString.totalInfluence_signVal_eq_two_mul_expect_pivotal
  ]
  scope := "For every Boolean function on a finite cube and either output b, a uniform input \
    starts at b and leaves b on flipping coordinate i with probability Infᵢ[f]/2. Summing gives \
    I[f] = 2 E[number of b-pivotal coordinates]. The signs +1 and −1 correspond to false and true."

register_result "odonnell-coordinate-influence-variance" where
  title := "Each coordinate influence is bounded by the variance"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.8",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 61" }
  ]
  theorems := [
    Cslib.BitString.influence_signVal_le_two_mul_min,
    Cslib.BitString.influence_signVal_le_expect_sub_expect_sq
  ]
  scope := "On the uniform finite cube, Infᵢ[f] ≤ 2 min(Pr[f = 1], Pr[f = −1]) ≤ Var[f] for \
    every Boolean function read as signs. The two probabilities are the relative Hamming \
    distances to the opposite constants. The proof uses directed pivotality and Proposition 1.15 \
    without Fourier formulas."
