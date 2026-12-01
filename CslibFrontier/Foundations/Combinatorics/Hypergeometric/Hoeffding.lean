/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card

import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Combinatorics.Hypergeometric
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive Exponential Concentration for Sampling Without Replacement

Symmetric exponential moment-generating function dominance of the hypergeometric distribution
(uniform `K`-element subsets of a finite domain) by independent Bernoulli trials, together with the
resulting additive exponential upper-tail bound.

## Main results

* `Cslib.Hypergeometric.hypergeometric_mgf_le_binomial`: MGF dominance with exponent `|A|` and
  Bernoulli parameter `K / |X|`.
* `Cslib.Hypergeometric.hypergeometric_mgf_le_binomial_sample`: symmetric MGF dominance with
  exponent `K` and Bernoulli parameter `|A| / |X|`.
* `Cslib.Hypergeometric.hypergeometric_upper_tail_le`: exponential upper-tail bound for `|A ∩ S|`
  over uniform `K`-subsets `S`.
-/

public section

namespace Cslib.Hypergeometric

/-! ### Shared symmetric exponential MGF expansion and dominance -/

/-- Exact symmetric binomial-moment expansion of the hypergeometric exponential moment:
`∑ S ∈ univ.powersetCard K, exp (t * |A ∩ S|)` equals
`C(N, K) * ∑ j ≤ min |A| K, (C(|A|, j) * C(K, j) / C(N, j)) * (exp t - 1) ^ j`. -/
private theorem sum_exp_card_inter_powersetCard_eq {X : Type*} [Fintype X] [DecidableEq X]
    {K : ℕ} (hK : K ≤ Fintype.card X) (A : Finset X) (t : ℝ) :
    ∑ S ∈ (Finset.univ : Finset X).powersetCard K, Real.exp (t * ((A ∩ S).card : ℝ)) =
      ((Fintype.card X).choose K : ℝ) *
        ∑ j ∈ Finset.range (min A.card K + 1),
          ((A.card.choose j : ℝ) * (K.choose j : ℝ) / ((Fintype.card X).choose j : ℝ)) *
            (Real.exp t - 1) ^ j := by
  set N := Fintype.card X
  set y : ℝ := Real.exp t - 1
  have h1y : 1 + y = Real.exp t := by dsimp only [y]; ring
  have hexp_eq : ∀ S ∈ (Finset.univ : Finset X).powersetCard K,
      Real.exp (t * ((A ∩ S).card : ℝ)) =
        ∑ j ∈ Finset.range (min A.card K + 1),
          (((A ∩ S).card.choose j : ℕ) : ℝ) * y ^ j := by
    intro S hS
    have hSc : S.card = K := (Finset.mem_powersetCard.mp hS).2
    have hle : (A ∩ S).card ≤ min A.card K :=
      le_min (Finset.card_le_card Finset.inter_subset_left)
        ((Finset.card_le_card Finset.inter_subset_right).trans_eq hSc)
    rw [show t * ((A ∩ S).card : ℝ) = ((A ∩ S).card : ℝ) * t by ring,
      Real.exp_natCast_mul, ← h1y, add_comm, add_pow]
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle))]
    · refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]
    · intro j _ hj
      have hgt : (A ∩ S).card < j := by simp only [Finset.mem_range] at hj; omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  rw [Finset.sum_congr rfl hexp_eq, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ min A.card K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjK : j ≤ K := hj_le.trans (min_le_right A.card K)
  have hjN : j ≤ N := hjK.trans hK
  have hcount :
      ∑ S ∈ (Finset.univ : Finset X).powersetCard K, (((A ∩ S).card.choose j : ℕ) : ℝ) =
        (A.card.choose j : ℝ) * ((N - j).choose (K - j) : ℝ) := by
    have hnat := Cslib.sum_choose_card_inter_powersetCard (Finset.subset_univ A) hjK
    rw [Finset.card_univ] at hnat
    simpa only [Nat.cast_sum, Nat.cast_mul] using congrArg (Nat.cast (R := ℝ)) hnat
  have hmul : (N.choose K : ℝ) * (K.choose j : ℝ) =
      (N.choose j : ℝ) * ((N - j).choose (K - j) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := N) hjK
  have hNj_ne : (N.choose j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hjN)).ne'
  rw [← Finset.sum_mul, hcount]
  have hcoeff : (A.card.choose j : ℝ) * ((N - j).choose (K - j) : ℝ) =
      (N.choose K : ℝ) * ((A.card.choose j : ℝ) * (K.choose j : ℝ) / (N.choose j : ℝ)) := by
    rw [mul_div_assoc', eq_div_iff hNj_ne]
    calc (A.card.choose j : ℝ) * ((N - j).choose (K - j) : ℝ) * (N.choose j : ℝ)
        = (A.card.choose j : ℝ) * ((N.choose j : ℝ) * ((N - j).choose (K - j) : ℝ)) := by ring
      _ = (A.card.choose j : ℝ) * ((N.choose K : ℝ) * (K.choose j : ℝ)) := by rw [hmul]
      _ = (N.choose K : ℝ) * ((A.card.choose j : ℝ) * (K.choose j : ℝ)) := by ring
  rw [hcoeff, mul_assoc]

/-- Binomial domination core: for `a ≤ N`, `0 < N`, and `y ≥ 0`,
`∑ j ≤ min a b, (C(a, j) * C(b, j) / C(N, j)) * y ^ j ≤ (1 + (a / N) * y) ^ b`. -/
private theorem sum_choose_mul_choose_div_choose_le {a b N : ℕ}
    (ha : a ≤ N) (hN : 0 < N) {y : ℝ} (hy : 0 ≤ y) :
    ∑ j ∈ Finset.range (min a b + 1),
      ((a.choose j : ℝ) * (b.choose j : ℝ) / (N.choose j : ℝ)) * y ^ j ≤
      (1 + ((a : ℝ) / N) * y) ^ b := by
  have hterm : ∀ j ∈ Finset.range (min a b + 1),
      ((a.choose j : ℝ) * (b.choose j : ℝ) / (N.choose j : ℝ)) * y ^ j ≤
        (b.choose j : ℝ) * (((a : ℝ) / N) * y) ^ j := by
    intro j hj
    have hj_le : j ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjN : j ≤ N := (hj_le.trans (min_le_left a b)).trans ha
    have hdiv := Nat.choose_div_choose_le_pow ha hN j hjN
    calc ((a.choose j : ℝ) * (b.choose j : ℝ) / (N.choose j : ℝ)) * y ^ j
        = (b.choose j : ℝ) * ((a.choose j : ℝ) / (N.choose j : ℝ)) * y ^ j := by ring
      _ ≤ (b.choose j : ℝ) * ((a : ℝ) / N) ^ j * y ^ j := by gcongr
      _ = (b.choose j : ℝ) * (((a : ℝ) / N) * y) ^ j := by rw [mul_pow]; ring
  calc ∑ j ∈ Finset.range (min a b + 1),
        ((a.choose j : ℝ) * (b.choose j : ℝ) / (N.choose j : ℝ)) * y ^ j
      ≤ ∑ j ∈ Finset.range (min a b + 1), (b.choose j : ℝ) * (((a : ℝ) / N) * y) ^ j :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ Finset.range (b + 1), (b.choose j : ℝ) * (((a : ℝ) / N) * y) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by
          positivity
    _ = (1 + ((a : ℝ) / N) * y) ^ b := by
        rw [add_comm 1, add_pow]
        refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]

/-- **Exponential MGF comparison for sampling without replacement** (marked-set exponent):
for any population `X` of size `N > 0`, sample size `K ≤ N`, fixed subset `A ⊆ X`, and `t ≥ 0`,
the sum of `exp (t * |A ∩ S|)` over all `K`-element subsets `S` is at most
`C(N, K) * (1 - K / N + (K / N) * exp t) ^ |A|`. -/
theorem hypergeometric_mgf_le_binomial {X : Type*} [Fintype X] [DecidableEq X]
    {K : ℕ} (hK : K ≤ Fintype.card X) (hN : 0 < Fintype.card X) (A : Finset X)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ S ∈ (Finset.univ : Finset X).powersetCard K, Real.exp (t * ((A ∩ S).card : ℝ)) ≤
      (((Finset.univ : Finset X).powersetCard K).card : ℝ) *
        (1 - (K : ℝ) / (Fintype.card X : ℝ) +
          ((K : ℝ) / (Fintype.card X : ℝ)) * Real.exp t) ^ A.card := by
  rw [sum_exp_card_inter_powersetCard_eq hK A t, Finset.card_powersetCard, Finset.card_univ]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hswap :
      ∑ j ∈ Finset.range (min A.card K + 1),
        ((A.card.choose j : ℝ) * (K.choose j : ℝ) / ((Fintype.card X).choose j : ℝ)) *
          (Real.exp t - 1) ^ j =
      ∑ j ∈ Finset.range (min K A.card + 1),
        ((K.choose j : ℝ) * (A.card.choose j : ℝ) / ((Fintype.card X).choose j : ℝ)) *
          (Real.exp t - 1) ^ j := by
    rw [Nat.min_comm]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hswap]
  have hle := sum_choose_mul_choose_div_choose_le hK hN (b := A.card)
    (sub_nonneg.mpr (Real.one_le_exp ht))
  convert hle using 2
  ring

/-- **Exponential MGF comparison for sampling without replacement** (sample-size exponent):
for any population `X` of size `N > 0`, sample size `K ≤ N`, fixed subset `A ⊆ X`, and `t ≥ 0`,
the sum of `exp (t * |A ∩ S|)` over all `K`-element subsets `S` is at most
`C(N, K) * (1 - |A| / N + (|A| / N) * exp t) ^ K`. -/
theorem hypergeometric_mgf_le_binomial_sample {X : Type*} [Fintype X] [DecidableEq X]
    {K : ℕ} (hK : K ≤ Fintype.card X) (hN : 0 < Fintype.card X) (A : Finset X)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ S ∈ (Finset.univ : Finset X).powersetCard K, Real.exp (t * ((A ∩ S).card : ℝ)) ≤
      (((Finset.univ : Finset X).powersetCard K).card : ℝ) *
        (1 - (A.card : ℝ) / (Fintype.card X : ℝ) +
          ((A.card : ℝ) / (Fintype.card X : ℝ)) * Real.exp t) ^ K := by
  rw [sum_exp_card_inter_powersetCard_eq hK A t, Finset.card_powersetCard, Finset.card_univ]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hle := sum_choose_mul_choose_div_choose_le (Finset.card_le_univ A) hN (b := K)
    (sub_nonneg.mpr (Real.one_le_exp ht))
  convert hle using 2
  ring

/-! ### Exponential upper-tail inequality -/

/-- **Hypergeometric exponential upper tail inequality**: for `K ≤ N = |X|` with `N > 0`,
any subset `A ⊆ X`, and any deviation `η ≥ 0`, the fraction of `K`-element subsets `S` satisfying
`|A ∩ S| ≥ (K / N + η) * |A|` is at most `exp (-2 * η ^ 2 * |A|)`. -/
theorem hypergeometric_upper_tail_le {X : Type*} [Fintype X] [DecidableEq X]
    {K : ℕ} (hK : K ≤ Fintype.card X) (hN : 0 < Fintype.card X) (A : Finset X)
    {η : ℝ} (hη : 0 ≤ η) :
    ((((Finset.univ : Finset X).powersetCard K).filter fun S =>
        ((K : ℝ) / (Fintype.card X : ℝ) + η) * (A.card : ℝ) ≤ ((A ∩ S).card : ℝ)).card : ℝ) ≤
      (((Finset.univ : Finset X).powersetCard K).card : ℝ) *
        Real.exp (-2 * η ^ 2 * (A.card : ℝ)) := by
  set N := Fintype.card X
  set p : ℝ := (K : ℝ) / (N : ℝ)
  set t : ℝ := 4 * η
  have ht : 0 ≤ t := by positivity
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one (Nat.cast_pos.mpr hN)]
    exact Nat.cast_le.mpr hK
  set B := ((Finset.univ : Finset X).powersetCard K).filter fun S =>
    (p + η) * (A.card : ℝ) ≤ ((A ∩ S).card : ℝ)
  have hmarkov :
      (B.card : ℝ) * Real.exp (t * ((p + η) * (A.card : ℝ))) ≤
        ∑ S ∈ (Finset.univ : Finset X).powersetCard K, Real.exp (t * ((A ∩ S).card : ℝ)) := by
    calc (B.card : ℝ) * Real.exp (t * ((p + η) * (A.card : ℝ)))
        = ∑ _S ∈ B, Real.exp (t * ((p + η) * (A.card : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ B, Real.exp (t * ((A ∩ S).card : ℝ)) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hcond := (Finset.mem_filter.mp hS).2
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcond ht)
      _ ≤ ∑ S ∈ (Finset.univ : Finset X).powersetCard K, Real.exp (t * ((A ∩ S).card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            (Real.exp_pos _).le
  have hmgf := hypergeometric_mgf_le_binomial hK hN A ht
  have hhoeff :
      (1 - p + p * Real.exp t) ^ A.card ≤ Real.exp ((p * t + t ^ 2 / 8) * (A.card : ℝ)) := by
    have h1 := Cslib.one_sub_add_mul_exp_le hp0 hp1 t
    have hbase : 0 ≤ 1 - p + p * Real.exp t := by
      have := Real.exp_pos t
      nlinarith
    calc (1 - p + p * Real.exp t) ^ A.card
        ≤ (Real.exp (p * t + t ^ 2 / 8)) ^ A.card := pow_le_pow_left₀ hbase h1 A.card
      _ = Real.exp ((p * t + t ^ 2 / 8) * (A.card : ℝ)) := by
          rw [← Real.exp_natCast_mul, mul_comm]
  have hcombined :
      (B.card : ℝ) * Real.exp (t * ((p + η) * (A.card : ℝ))) ≤
        (((Finset.univ : Finset X).powersetCard K).card : ℝ) *
          Real.exp ((p * t + t ^ 2 / 8) * (A.card : ℝ)) :=
    hmarkov.trans (hmgf.trans (mul_le_mul_of_nonneg_left hhoeff (Nat.cast_nonneg _)))
  have hpos : 0 < Real.exp (t * ((p + η) * (A.card : ℝ))) := Real.exp_pos _
  rw [← le_div_iff₀ hpos, mul_div_assoc, ← Real.exp_sub] at hcombined
  convert hcombined using 2
  congr 1
  dsimp [t]
  ring

end Cslib.Hypergeometric
