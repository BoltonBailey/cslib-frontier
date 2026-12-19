/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin.CrootLevPach
public import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin.NaslundSawin
public import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin.SliceRank
public import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin.TricoloredCapSet

/-!
# Tao's slice-rank method, Ellenberg–Gijswijt & Croot–Lev–Pach cap sets, and Naslund–Sawin bounds

Umbrella module re-exporting the pure-algebraic, zero-`Real`, zero-`Complex`
(`assert_not_exists Real`, `assert_not_exists Complex`) formalization of Tao's polynomial
slice-rank method and its flagship exponential upper and lower bounds in additive and extremal
combinatorics:

1. `SliceRank`: Tao's all-field, all-arity diagonal slice-rank theorem
   (`hasOrderSliceRankLe_diagonal_iff`, `exists_ortho_card_support_ge`,
   `hasOrderSliceRankLe_of_covered_sum`; [Tao2016SliceRank]).
2. `TricoloredCapSet`: tri-colored sum-free and Ellenberg–Gijswijt odd-prime cap-set upper bounds
   (`card_tricoloredSumFree_shift_le_lowDeg`, `card_tricoloredSumFree_prod_le_lowDeg`,
   `card_tricoloredSumFree_le_lowDeg`, `tricoloredSumFree_pow_mul_le_all_prime`,
   `card_threeAPFree_le_lowDeg`, `card_threeAPFree_zmod3_cube_le`,
   `card_threeAPFree_all_odd_prime_le`, `lowDegMonomialCount_pow_le_of_weight`,
   `lowDegMonomialCount_pow_le_all_prime`; [BlasiakChurchCohnGrochowNaslundSawinUmans2017],
   [EllenbergGijswijt2017]), paired with the `20`-element Pellegrino cap set `pellegrinoCap4` and
   product-cap lower bounds (`exists_threeAPFree_prodConcat`,
   `threeAPFree_and_card_pellegrinoCap4`, `exists_threeAPFree_zmod3_twenty_pow`; [Pellegrino1970],
   [Edel2004]).
3. `CrootLevPach`: Croot–Lev–Pach exponential `3`-AP-free upper and lower bounds on `(ZMod 4)^n`
   (`IsZModFourThreeAPFree`, `instDecidableIsZModFourThreeAPFree`, `card_zmodFour_threeAPFree_le`,
   `card_zmodFour_threeAPFree_cube_le`, `exists_zmodFour_threeAPFree_six_pow`; [CrootLevPach2017]).
4. `NaslundSawin`: Naslund–Sawin exponential `3`-sunflower-free uniform and general upper bounds
   and product-power lower bounds on `¬ Cslib.ContainsSunflower 3 ℱ`
   (`card_uniform_threeSunflowerFree_le`, `card_uniform_threeSunflowerFree_cube_le`,
   `card_threeSunflowerFree_cube_le`, `exists_uniform_threeSunflowerFree_pow`,
   `exists_threeSunflowerFree_three_pow`; [NaslundSawin2017]).

## Scope

Cap-set bounds here are specialized to prime fields `ZMod p` (for odd primes `p`) and `ZMod 4`,
rather than general prime-power fields `𝔽_q`.

## Relationship to existing modules

* `CslibFrontier.Foundations.Combinatorics.Sunflower` and `Sunflower/LowerBound` define
  `Cslib.ContainsSunflower` and prove universe-independent bounds for `w`-uniform `r`-sunflower-free
  families (`O(r)^w`), whereas Naslund–Sawin bounds `¬ Cslib.ContainsSunflower 3 ℱ` subfamilies of
  `2^(Fin n)` exponentially below `2 ^ n` as `n → ∞`, and `exists_threeSunflowerFree_three_pow`
  achieves base `3^(1/3)`, improving on the `2^(1/2)` base of `Cslib.Sunflower.graphFamily (Fin m)
  (Fin 2)`.
* Cap-set results use Mathlib's `ThreeAPFree` directly on `Fin n → ZMod p` (for odd `p`,
  `ThreeAPFree` agrees with distinct-triple `3`-AP-freeness `x + y = 2 • z → x = y`, whereas on
  `(ZMod 4)^n`, `2`-torsion makes `ThreeAPFree` strictly stronger than distinct-triple
  `3`-AP-freeness `IsZModFourThreeAPFree`).

## References

* T. Tao, *A symmetric formulation of the Croot–Lev–Pach–Ellenberg–Gijswijt capset bound*, blog note
  (2016) [Tao2016SliceRank].
* J. Blasiak, T. Church, H. Cohn, J. A. Grochow, E. Naslund, W. F. Sawin, and C. Umans, *On cap
  sets and the group-theoretic approach to matrix multiplication*, Discrete Analysis (2017)
  [BlasiakChurchCohnGrochowNaslundSawinUmans2017].
* J. S. Ellenberg and D. Gijswijt, *On large subsets of `𝔽_q^n` with no three-term arithmetic
  progression*, Annals of Mathematics (2017) [EllenbergGijswijt2017].
* G. Pellegrino, *Sul massimo ordine delle calotte in `S_{4, 3}`*, Matematiche (1970)
  [Pellegrino1970]; Y. Edel, *Extensions of generalized product caps*, Designs, Codes and
  Cryptography (2004) [Edel2004].
* E. Croot, V. F. Lev, and P. P. Pach, *Progression-free sets in `ℤ_4^n` are exponentially small*,
  Annals of Mathematics (2017) [CrootLevPach2017].
* E. Naslund and W. F. Sawin, *Upper bounds for sunflower-free sets*, Forum of Mathematics, Sigma
  (2017) [NaslundSawin2017].
-/

assert_not_exists Real
assert_not_exists Complex
