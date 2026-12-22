/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Finset.PowersetCard
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Combinatorial `2m`-th central moment bounds

This module provides the shared, scale- and variance-aware `2m`-th central moment engine behind the
limited-independence concentration bounds in `CslibFrontier.Probability.KWiseIndependent`,
`CslibFrontier.Probability.KWiseIndependent.Concentration`, and
`CslibFrontier.Probability.KWiseIndependent.VarianceTail` (following the moment method of
[BellareRompel1994] and [SchmidtSiegelSrinivasan1995]), and re-exports
`Cslib.Probability.factorial_mul_sum_powersetCard_prod_le` (from
`Cslib.ForMathlib.Finset.factorial_mul_sum_powersetCard_prod_le`) for downstream callers
including `CslibFrontier.Probability.KWiseIndependent.FallingMoment`.

Given a family of variables whose uniform expectations of products of powers on at most `2 * m`
coordinates factor through per-coordinate moments `μ : X → ℕ → 𝕜` satisfying `μ x 1 = 0` and
`|μ x c| ≤ v x * B ^ (c - 2)` for `2 ≤ c ≤ 2 * m`, `Cslib.Probability.expect_sum_pow_two_mul_le`
expands the `2m`-th power, discards tuples with a singleton fiber, and groups the remaining tuples
by their `r`-element image (retaining the `1 / r!` symmetry factor) to obtain

`∑ r ∈ range (m + 1), r ^ (2 * m) / r! * B ^ (2 * (m - r)) * (∑ x ∈ S, v x) ^ r`,

which simultaneously recovers the `m ^ (2 * m) * #S ^ m` bound, the heterogeneous variance bound,
and the `2 * (3 * m * μ) ^ m` bound in the regime `2 * m ≤ 3 * μ`.

## Main results

* `Cslib.Probability.sum_pow_div_factorial_le_pow`:
  `∑ r ∈ range (m + 1), r ^ n / r! ≤ m ^ n` for every `0 < n`.
* `Cslib.Probability.expect_sum_pow_two_mul_le`: uniform-average (`𝔼`) `2m`-th central moment bound
  for any family of variables whose products of powers on at most `2 * m` coordinates factor.
* `Cslib.Probability.abs_expect_pow_le_mul_pow`:
  `|𝔼 y, Z y ^ c| ≤ (𝔼 y, Z y ^ 2) * B ^ (c - 2)` when `|Z y| ≤ B` and `2 ≤ c`.
* `Cslib.Probability.dens_le_abs_le_expect_pow_two_mul_div`: `2m`-th moment Markov tail bound for
  uniform finite averages.

## References

* [M. Bellare and J. Rompel, *Randomness-Efficient Oblivious Sampling*][BellareRompel1994]
* [J. P. Schmidt, A. Siegel, and A. Srinivasan, *Chernoff–Hoeffding Bounds for Applications with
  Limited Independence*][SchmidtSiegelSrinivasan1995]
-/

public section

namespace Cslib.Probability

open Finset
open Fintype (piFinset mem_piFinset card_piFinset piFinset_of_isEmpty)
open scoped BigOperators

section OrderedSemiring

variable {X R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

export Cslib.ForMathlib.Finset (factorial_mul_sum_powersetCard_prod_le)

/-- Weighted count of `n`-tuples in `S` with exact image size `r`: grouping by the `r`-element
image `T ∈ S.powersetCard r` leaves at most `r ^ n` tuples per image and retains the `r!`
symmetry factor from `factorial_mul_sum_powersetCard_prod_le`. -/
private theorem factorial_mul_sum_prod_image_card_eq_le [DecidableEq X] (S : Finset X) (v : X → R)
    (hv : ∀ x ∈ S, 0 ≤ v x) (n r : ℕ) :
    (r.factorial : R) *
      ∑ t ∈ {t ∈ piFinset fun _ : Fin n => S | #(univ.image t) = r},
        ∏ x ∈ univ.image t, v x ≤
      (r : R) ^ n * (∑ x ∈ S, v x) ^ r := by
  let Tr := {t ∈ piFinset fun _ : Fin n => S | #(univ.image t) = r}
  rw [← sum_fiberwise_of_maps_to (s := Tr) (g := fun t => univ.image t) (t := S.powersetCard r)
    fun t ht => mem_powersetCard.2 ⟨image_subset_iff.2 fun j _ =>
      mem_piFinset.1 (mem_filter.1 ht).1 j, (mem_filter.1 ht).2⟩]
  have hfib : ∀ T ∈ S.powersetCard r,
      ∑ t ∈ Tr with univ.image t = T, ∏ x ∈ univ.image t, v x ≤
        (r : R) ^ n * ∏ x ∈ T, v x := fun T hT => by
    obtain ⟨hTS, hTc⟩ := mem_powersetCard.1 hT
    have heq : ∑ t ∈ Tr with univ.image t = T, ∏ x ∈ univ.image t, v x =
        ∑ t ∈ Tr with univ.image t = T, ∏ x ∈ T, v x :=
      sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2]
    rw [heq, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun x hx => hv x (hTS hx))
    have hcnt : #({t ∈ Tr | univ.image t = T}) ≤ r ^ n := by
      refine (card_le_card (t := piFinset fun _ : Fin n => T) fun t ht => ?_).trans
        (by simp [card_piFinset, hTc])
      exact mem_piFinset.2 fun j => (mem_filter.1 ht).2 ▸ mem_image_of_mem t (mem_univ j)
    simpa only [Nat.cast_pow] using (Nat.mono_cast hcnt : _ ≤ ((r ^ n : ℕ) : R))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hfib) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (factorial_mul_sum_powersetCard_prod_le S v hv r) (by positivity)

end OrderedSemiring

section OrderedField

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

private theorem sum_inv_factorial_le_three (m : ℕ) :
    ∑ j ∈ range m, (1 : 𝕜) / j.factorial ≤ 3 := by
  cases m with
  | zero => simp
  | succ t =>
    have hgeom : ∑ j ∈ range t, ((1 : 𝕜) / 2) ^ j ≤ 2 := by
      rw [← Nat.Ico_zero_eq_range]
      exact (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans_eq (by norm_num)
    rw [sum_range_succ', Nat.factorial_zero, Nat.cast_one, div_one]
    have htail : ∑ j ∈ range t, (1 : 𝕜) / ((j + 1).factorial : 𝕜) ≤
        ∑ j ∈ range t, ((1 : 𝕜) / 2) ^ j := sum_le_sum fun j _ => by
      have htwo : 2 ^ j ≤ (j + 1).factorial := by
        simpa [Nat.add_comm] using Nat.factorial_mul_pow_le_factorial (m := 1) (n := j)
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast htwo)
    linarith

/-- For every positive exponent `n` and every `m : ℕ`,
`∑ r ∈ range (m + 1), r ^ n / r! ≤ m ^ n`. -/
theorem sum_pow_div_factorial_le_pow {m n : ℕ} (hn : 0 < n) :
    ∑ r ∈ range (m + 1), (r : 𝕜) ^ n / r.factorial ≤ (m : 𝕜) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rcases m with _ | _ | _ | m
  · simp
  · simp [sum_range_succ]
  · have h1 : (1 : 𝕜) ≤ (2 : 𝕜) ^ k := one_le_pow₀ (by norm_num)
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.cast_zero, Nat.cast_one,
      one_pow, Nat.factorial_zero, Nat.factorial_one, div_one, pow_succ, mul_zero]
    norm_num
    linarith
  · rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero k), zero_div, add_zero]
    have hle : ∑ j ∈ range (m + 3), ((j + 1 : ℕ) : 𝕜) ^ (k + 1) / ((j + 1).factorial : 𝕜) ≤
        ∑ j ∈ range (m + 3), ((m + 3 : ℕ) : 𝕜) ^ k * ((1 : 𝕜) / j.factorial) :=
      sum_le_sum fun j hj => by
        rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ (by positivity),
          mul_one_div]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast Nat.succ_le_of_lt (mem_range.1 hj)) k) (Nat.cast_nonneg _)
    refine hle.trans ?_
    rw [← mul_sum, pow_succ]
    exact mul_le_mul_of_nonneg_left
      ((sum_inv_factorial_le_three _).trans (by exact_mod_cast (show 3 ≤ m + 3 by omega)))
      (by positivity)

private theorem prod_fiber_moment_le {X : Type*} [DecidableEq X]
    {S : Finset X} {m : ℕ} {μ : X → ℕ → 𝕜} {v : X → 𝕜} {B : 𝕜}
    (hv : ∀ x ∈ S, 0 ≤ v x) (hzero : ∀ x ∈ S, μ x 1 = 0)
    (hmom : ∀ x ∈ S, ∀ c, 2 ≤ c → c ≤ 2 * m → |μ x c| ≤ v x * B ^ (c - 2))
    {t : Fin (2 * m) → X} (ht : t ∈ piFinset fun _ => S) :
    ∏ x ∈ univ.image t, μ x #{j : Fin (2 * m) | t j = x} ≤
      if #(univ.image t) ≤ m then
        B ^ (2 * (m - #(univ.image t))) * ∏ x ∈ univ.image t, v x
      else 0 := by
  set I := univ.image t
  have htS : I ⊆ S := image_subset_iff.2 fun j _ => mem_piFinset.1 ht j
  by_cases hex1 : ∃ x ∈ I, #{j : Fin (2 * m) | t j = x} = 1
  · obtain ⟨x, hx, hc1⟩ := hex1
    rw [prod_eq_zero hx (hc1 ▸ hzero x (htS hx))]
    split_ifs
    · exact mul_nonneg ((even_two_mul _).pow_nonneg B) (prod_nonneg fun z hz => hv z (htS hz))
    · exact le_rfl
  push Not at hex1
  have hge2 : ∀ x ∈ I, 2 ≤ #{j : Fin (2 * m) | t j = x} := fun x hx => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 hx
    have hpos : 0 < #{j' : Fin (2 * m) | t j' = t j} := card_pos.2 ⟨j, by simp⟩
    exact Nat.lt_of_le_of_ne hpos (Ne.symm (hex1 _ hx))
  have hsum_c : ∑ x ∈ I, #{j : Fin (2 * m) | t j = x} = 2 * m := by
    simpa using (card_eq_sum_card_image t (univ : Finset (Fin (2 * m)))).symm
  have hadd : ∑ x ∈ I, (#{j : Fin (2 * m) | t j = x} - 2) + #I * 2 = 2 * m := by
    rw [show #I * 2 = ∑ _x ∈ I, 2 by rw [sum_const, smul_eq_mul], ← sum_add_distrib]
    exact (sum_congr rfl fun x hx => Nat.sub_add_cancel (hge2 x hx)).trans hsum_c
  simp only [show #I ≤ m by omega, ↓reduceIte]
  refine ((le_abs_self _).trans_eq (abs_prod _ _)).trans ?_
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun x hx =>
    hmom x (htS hx) _ (hge2 x hx) ((card_filter_le _ _).trans (by simp))).trans_eq ?_
  rw [prod_mul_distrib, prod_pow_eq_pow_sum,
    show ∑ x ∈ I, (#{j : Fin (2 * m) | t j = x} - 2) = 2 * (m - #I) by omega, mul_comm]

/-- **Distribution-free `2m`-th central moment bound**: given a table of coordinate moments
`μ : X → ℕ → 𝕜` with zero first moment (`μ x 1 = 0`) and scale-and-variance bound
`|μ x c| ≤ v x * B ^ (c - 2)` for all `2 ≤ c ≤ 2 * m`, the sum over all `2m`-tuples in `S` of the
product of fiber moments is at most
`∑ r ∈ range (m + 1), r ^ (2 * m) / r! * B ^ (2 * (m - r)) * (∑ x ∈ S, v x) ^ r`.

Any tuple with a singleton fiber contributes `0`; the remaining tuples have every fiber of size at
least `2`, hence at most `m` distinct entries, and are grouped by image cardinality `r`. -/
private theorem sum_prod_fiber_moment_le {X : Type*} [DecidableEq X]
    (S : Finset X) (m : ℕ) (μ : X → ℕ → 𝕜) (v : X → 𝕜) (B : 𝕜)
    (hzero : ∀ x ∈ S, μ x 1 = 0)
    (hmom : ∀ x ∈ S, ∀ c, 2 ≤ c → c ≤ 2 * m → |μ x c| ≤ v x * B ^ (c - 2)) :
    ∑ t ∈ piFinset fun _ : Fin (2 * m) => S,
        ∏ x ∈ univ.image t, μ x #{j : Fin (2 * m) | t j = x} ≤
      ∑ r ∈ range (m + 1),
        (r : 𝕜) ^ (2 * m) / r.factorial * B ^ (2 * (m - r)) * (∑ x ∈ S, v x) ^ r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [piFinset_of_isEmpty]
  have hv : ∀ x ∈ S, 0 ≤ v x := fun x hx => by
    simpa using (abs_nonneg (μ x 2)).trans (hmom x hx 2 le_rfl (by omega))
  let P := piFinset fun _ : Fin (2 * m) => S
  refine (sum_le_sum fun t ht => prod_fiber_moment_le hv hzero hmom ht).trans ?_
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (g := fun t => #(univ.image t))
    (t := range (m + 1)) fun t ht => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 ht).2)]
  refine sum_le_sum fun r _ => ?_
  have hB : 0 ≤ B ^ (2 * (m - r)) := (even_two_mul _).pow_nonneg B
  have hfac : (0 : 𝕜) < r.factorial := by exact_mod_cast r.factorial_pos
  rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], ← mul_sum]
  have hsub : ∑ t ∈ {t ∈ P | #(univ.image t) ≤ m} with #(univ.image t) = r,
        ∏ x ∈ univ.image t, v x ≤
      ∑ t ∈ P with #(univ.image t) = r, ∏ x ∈ univ.image t, v x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _)) fun t ht _ =>
      prod_nonneg fun x hx => hv x (image_subset_iff.2
        (fun j _ => mem_piFinset.1 (mem_filter.1 ht).1 j) hx)
  refine (mul_le_mul_of_nonneg_left hsub hB).trans ?_
  rw [mul_right_comm, mul_comm _ (B ^ (2 * (m - r))), div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left
    ((le_div_iff₀' hfac).2 (factorial_mul_sum_prod_image_card_eq_le S v hv (2 * m) r)) hB

/-- **Uniform-average `2m`-th central moment bound under `2m`-wise factorization**: if the
uniform expectation of any product of powers of `Z x` over at most `2 * m` coordinates in `S`
factors into `∏ x ∈ T, μ x (c x)` with `μ x 1 = 0` and `|μ x c| ≤ v x * B ^ (c - 2)` for
`2 ≤ c ≤ 2 * m`, then `𝔼 i, (∑ x ∈ S, Z x i) ^ (2 * m)` is at most
`∑ r ∈ range (m + 1), r ^ (2 * m) / r! * B ^ (2 * (m - r)) * (∑ x ∈ S, v x) ^ r`. -/
theorem expect_sum_pow_two_mul_le {ι X : Type*} [Fintype ι]
    (S : Finset X) (m : ℕ) (Z : X → ι → 𝕜) (μ : X → ℕ → 𝕜) (v : X → 𝕜) (B : 𝕜)
    (hfactor : ∀ T : Finset X, T ⊆ S → #T ≤ 2 * m → ∀ c : X → ℕ,
      (𝔼 i, ∏ x ∈ T, Z x i ^ c x) = ∏ x ∈ T, μ x (c x))
    (hzero : ∀ x ∈ S, μ x 1 = 0)
    (hmom : ∀ x ∈ S, ∀ c, 2 ≤ c → c ≤ 2 * m → |μ x c| ≤ v x * B ^ (c - 2)) :
    𝔼 i, (∑ x ∈ S, Z x i) ^ (2 * m) ≤
      ∑ r ∈ range (m + 1),
        (r : 𝕜) ^ (2 * m) / r.factorial * B ^ (2 * (m - r)) * (∑ x ∈ S, v x) ^ r := by
  classical
  conv_lhs => simp only [sum_pow']
  rw [expect_sum_comm]
  refine (sum_congr rfl fun t ht => ?_).trans_le (sum_prod_fiber_moment_le S m μ v B hzero hmom)
  have hprod (i : ι) :
      ∏ j : Fin (2 * m), Z (t j) i = ∏ x ∈ univ.image t, Z x i ^ #{j | t j = x} :=
    prod_comp (fun x => Z x i) t
  simp only [hprod]
  exact hfactor (univ.image t) (image_subset_iff.2 fun j _ => mem_piFinset.1 ht j)
    (card_image_le.trans (by simp)) _

/-- Higher-moment reduction for a bounded variable: if `|Z y| ≤ B` everywhere and `2 ≤ c`, then
`|𝔼 y, Z y ^ c| ≤ (𝔼 y, Z y ^ 2) * B ^ (c - 2)`. -/
theorem abs_expect_pow_le_mul_pow {Y : Type*} [Fintype Y]
    {Z : Y → 𝕜} {B : 𝕜} (hB : ∀ y, |Z y| ≤ B) {c : ℕ} (hc : 2 ≤ c) :
    |𝔼 y, Z y ^ c| ≤ (𝔼 y, Z y ^ 2) * B ^ (c - 2) := by
  calc |𝔼 y, Z y ^ c|
      ≤ 𝔼 y, |Z y ^ c| := abs_expect_le _ _
    _ ≤ 𝔼 y, Z y ^ 2 * B ^ (c - 2) := expect_le_expect fun y _ => by
        rw [abs_pow, ← Nat.add_sub_cancel' hc, pow_add, sq_abs, Nat.add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hB y) _) (sq_nonneg _)
    _ = (𝔼 y, Z y ^ 2) * B ^ (c - 2) := (expect_mul _ _ _).symm

/-- **`2m`-th moment Markov tail bound** for a uniform finite average: for `0 < a`, the fraction
of `i : ι` with `a ≤ |f i|` is at most `(𝔼 i, f i ^ (2 * m)) / a ^ (2 * m)`. -/
theorem dens_le_abs_le_expect_pow_two_mul_div {ι : Type*} [Fintype ι]
    (f : ι → 𝕜) (m : ℕ) {a : 𝕜} (ha : 0 < a) :
    (dens {i | a ≤ |f i|} : 𝕜) ≤ (𝔼 i, f i ^ (2 * m)) / a ^ (2 * m) := by
  have hpow : 0 < a ^ (2 * m) := pow_pos ha _
  rw [le_div_iff₀ hpow, mul_comm]
  have hsub : ({i | a ≤ |f i|} : Finset ι) ⊆
      ({i | a ^ (2 * m) ≤ f i ^ (2 * m)} : Finset ι) := fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact (pow_le_pow_left₀ ha.le hi _).trans_eq ((even_two_mul m).pow_abs _)
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast dens_le_dens hsub) hpow.le).trans
    (Fintype.mul_dens_filter_le_expect (fun _ => (even_two_mul m).pow_nonneg _) _)

end OrderedField

end Cslib.Probability
