/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.StirlingBellTouchardBernoulliAndVonStaudtClausen.BellTouchard
public import CslibFrontier.Foundations.Combinatorics.StirlingBellTouchardBernoulliAndVonStaudtClausen.KummerVoronoi
public import CslibFrontier.Foundations.Combinatorics.StirlingBellTouchardBernoulliAndVonStaudtClausen.StirlingAlgebra
public import CslibFrontier.Foundations.Combinatorics.StirlingBellTouchardBernoulliAndVonStaudtClausen.StirlingCounts
public import CslibFrontier.Foundations.Combinatorics.StirlingBellTouchardBernoulliAndVonStaudtClausen.VonStaudtClausen

/-!
# Stirling Numbers, Bell & Touchard Congruences, Bernoulli Numbers, von Staudt–Clausen, and Kummer

Umbrella module re-exporting the strictly zero-`Real`, zero-`Complex`, and zero-`p`-adic
(`assert_not_exists Real`, `assert_not_exists Complex`) theory of Stirling numbers, Bell and
Touchard–Williams congruences, Bernoulli numbers, Faulhaber's formula, von Staudt–Clausen,
Voronoi–Adams, and Kummer congruences:

* `StirlingBellTouchardBernoulliAndVonStaudtClausen.StirlingCounts`: `stirlingCycleCount`,
  `card_perm_cycleCount_eq_stirlingFirst`, `card_surjective_eq_factorial_mul_stirlingSecond`, and
  `card_finpartition_eq_stirlingSecond`.
* `StirlingBellTouchardBernoulliAndVonStaudtClausen.StirlingAlgebra`: `signedStirlingFirst`,
  `stirling_pos_and_rowSum`, `factorial_mul_stirlingSecond_eq_alternating_sum`,
  `stirling_pochhammer_expansions`, `stirling_matrix_inversion`, and `stirling_strict_logConcave`.
* `StirlingBellTouchardBernoulliAndVonStaudtClausen.BellTouchard`:
  `bell_eq_sum_stirlingSecond_and_card_finpartition`, `touchard_prime_pow_congruence`,
  `touchard_congruence`, and `touchard_period_congruence`.
* `StirlingBellTouchardBernoulliAndVonStaudtClausen.Bernoulli`: `bernoulliQ`,
  `bernoulliQ_zero_one_and_recurrence`, `bernoulliPolyQ`, `bernoulliPolyQ_appell_diff_and_refl`,
  `bernoulliQ_odd_eq_zero`, `faulhaber_sum_pow`, `bernoulliQ_eq_sum_stirlingSecond`, and
  `bernoulliQ_small_and_ramanujan_691`.
* `StirlingBellTouchardBernoulliAndVonStaudtClausen.VonStaudtClausen`: `vonStaudtPrimes` and
  `von_staudt_clausen`.
* `StirlingBellTouchardBernoulliAndVonStaudtClausen.KummerVoronoi`:
  `adams_and_voronoi_mod_prime_bernoulli_congruence` and `kummer_bernoulli_congruence`.
-/

assert_not_exists Real
assert_not_exists Complex
