/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.FiniteFieldSumProduct.Petridis
public import CslibFrontier.Foundations.Combinatorics.Additive.FiniteFieldSumProduct.SarkozyGaraev
public import CslibFrontier.Foundations.Combinatorics.Additive.FiniteFieldSumProduct.Rigidity
public import CslibFrontier.Foundations.Combinatorics.Additive.FiniteFieldSumProduct.KatzShenBourgainKatzTao

/-!
# Finite-field sum–product, Relative Petridis, and Garaev–Sárközy inequalities

Umbrella module re-exporting the strictly zero-`Real` (`assert_not_exists Real`), purely
combinatorial and algebraic formalization of finite-field additive combinatorics across four
focused submodules:

1. **Relative Petridis / Katz–Shen Plünnecke (`Petridis`):**
   Division-free `ℕ` large-subset two-summand Plünnecke–Petridis inequality
   `petridis_katz_shen_subset_mul` (and its `@[to_additive]` pair `petridis_katz_shen_subset_add`).
2. **Pure-`ℤ` Sárközy (2005) and Garaev (2008) large-set pincer (`SarkozyGaraev`):**
   Exact pure-`ℤ` discrepancy inequality for `a + b = c * d` (`sarkozy_card_add_eq_mul_sq_le`),
   sharpened solvability down to non-strict equality `q ^ 3 ≤ #A * #B * #C * #D`
   (`sarkozy_exists_add_eq_mul`, matched by `sarkozy_exists_no_add_eq_mul`), expansion past `q / 2`
   and two-fold full-field covering (`card_add_mul_gt_half_and_two_eq_univ`, paired with
   `exists_card_eq_half_not_zero_mem_add_mul`), Garaev's exact and unrestricted large-set
   sum–product bounds (`garaev_sum_product_exact`, `garaev_sum_product_all`), and Garaev's matching
   `< 4 * p * N` extremal construction in `ZMod p` (`garaev_exists_extremal_sum_product`).
3. **Subfield-coset rigidity (`Rigidity`):**
   Exact all-field subfield-coset sum–product rigidity characterization
   `max_card_add_card_mul_eq_iff` and its prime-field specialization
   `max_card_add_card_mul_eq_iff_zmod`.
4. **Log-free Katz–Shen (2008) `ZMod p` and Bourgain–Katz–Tao (2004) sum–product
   (`KatzShenBourgainKatzTao`):**
   `katz_shen_sum_product`, `katz_shen_diff_product`, `katz_shen_pow_fourteen_le`, the seamless
   all-scale `15 / 14` bound `sum_product_pow_fifteen_le`, and the log-free `25 / 24`
   subfield-avoiding dichotomy `bourgain_katz_tao_finiteField_sum_product`.

## Main results

* `Cslib.Combinatorics.Additive.petridis_katz_shen_subset_mul` (and its `@[to_additive]` pair
  `Cslib.Combinatorics.Additive.petridis_katz_shen_subset_add`).
* `Cslib.Combinatorics.Additive.sum_erase_zero_sq_sum_sub_mul_eq`,
  `Cslib.Combinatorics.Additive.sarkozy_card_add_eq_mul_sq_le`,
  `Cslib.Combinatorics.Additive.sarkozy_exists_add_eq_mul`,
  `Cslib.Combinatorics.Additive.sarkozy_exists_no_add_eq_mul`,
  `Cslib.Combinatorics.Additive.card_add_mul_gt_half_and_two_eq_univ`,
  `Cslib.Combinatorics.Additive.exists_card_eq_half_not_zero_mem_add_mul`,
  `Cslib.Combinatorics.Additive.garaev_sum_product_exact`,
  `Cslib.Combinatorics.Additive.garaev_sum_product_all`,
  `Cslib.Combinatorics.Additive.garaev_exists_extremal_sum_product`.
* `Cslib.Combinatorics.Additive.katz_shen_sum_product`,
  `Cslib.Combinatorics.Additive.katz_shen_diff_product`,
  `Cslib.Combinatorics.Additive.katz_shen_pow_fourteen_le`,
  `Cslib.Combinatorics.Additive.sum_product_pow_fifteen_le`,
  `Cslib.Combinatorics.Additive.max_card_add_card_mul_eq_iff`,
  `Cslib.Combinatorics.Additive.max_card_add_card_mul_eq_iff_zmod`,
  `Cslib.Combinatorics.Additive.bourgain_katz_tao_finiteField_sum_product`.

## References

* J. Bourgain, N. H. Katz, and T. Tao, *A sum-product estimate in finite fields, and applications*,
  Geom. Funct. Anal. (2004).
* M. Z. Garaev, *An explicit sum-product estimate in `𝔽_p`*, Int. Math. Res. Not. (2007).
* M. Z. Garaev, *The sum-product estimate for large subsets of prime fields*, Proc. Amer. Math.
  Soc. (2008).
* N. H. Katz and C.-Y. Shen, *A slight improvement to Garaev's sum product estimate*, Proc. Amer.
  Math. Soc. (2008).
* G. Petridis, *New proofs of Plünnecke-type estimates for product sets in groups*, Combinatorica
  (2012).
* I. Z. Ruzsa, *An application of graph theory to additive number theory* (1989); *An analog of
  Freiman's theorem in groups*, Astérisque (1999).
* A. Sárközy, *On sums and products of residues modulo `p`*, Acta Arith. (2005).
-/

assert_not_exists Real
