/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Counting tuples of bounded weight

Give each coordinate `i` of a tuple `β : ι → ℕ` a positive weight `w i`, with at most `m`
coordinates of each weight. This file bounds the number of tuples of total weight
`∑ i, w i * β i < p` by the partition generating function:

* for every `θ > 0` there are at most `exp (θ p + m π² / (6 θ))` of them
  (`Cslib.card_le_exp_of_sum_mul_lt`);
* taking `θ = √(m / p)`, there are at most `2 ^ (4 ⌊√(m p)⌋ + 4)`
  (`Cslib.card_le_two_pow_of_sum_mul_lt`).

This is the count (D.15) of the exponent tuples of the modes in the proof of the Boolean tensor
contraction theorem of [OpenAI2026ETH] (§D.4.5, pp. 62–63), where the modes play the coordinates
and their weights are their divisibility exponents.

**The proof.** Put `x = e^{-θ}`. Every tuple of weight below `p` has `x ^ (weight) ≥ x ^ p`, and the
sum of `x ^ (weight)` over all tuples is at most the generating product `∏ i, (1 - x ^ w i)⁻¹`.
Its logarithm is `∑ i, -log (1 - x ^ w i)`, which is at most `m` times the sum of
`-log (1 - e^{-θ j})` over the distinct weights `j`. Expanding the logarithm and summing the
geometric series bounds that sum (`Cslib.sum_neg_log_one_sub_exp_le`):

  `∑_{j ≥ 1} -log (1 - e^{-θ j}) = ∑_{h ≥ 1} 1 / (h (e^{θ h} - 1)) ≤ (1 / θ) ∑_{h ≥ 1} 1 / h²
    = π² / (6 θ)`,

using `e^y - 1 ≥ y` and `∑ 1 / h² = π² / 6` (`hasSum_zeta_two`).

## Main results

* `Cslib.sum_neg_log_one_sub_exp_le`: `∑_{j ∈ s} -log (1 - e^{-θ j}) ≤ π² / (6 θ)` for a finite
  set `s` of positive integers.
* `Cslib.card_le_exp_of_sum_mul_lt`: the generating-function bound on the number of tuples.
* `Cslib.card_le_two_pow_of_sum_mul_lt`: its natural-number form `2 ^ (4 ⌊√(m p)⌋ + 4)`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §D.4.5, the count (D.15)
  and the estimate following it (pp. 62–63).
-/

public section

namespace Cslib

open Finset Real

/-- **The logarithm of the partition generating function.** For `θ > 0` and every finite set
`s` of positive integers, `∑_{j ∈ s} -log (1 - e^{-θ j}) ≤ π² / (6 θ)`. -/
theorem sum_neg_log_one_sub_exp_le {θ : ℝ} (hθ : 0 < θ) (s : Finset ℕ) (hs : 0 ∉ s) :
    ∑ j ∈ s, -log (1 - exp (-(θ * j))) ≤ π ^ 2 / (6 * θ) := by
  have hterm : ∀ j ∈ s, HasSum (fun h : ℕ => exp (-(θ * j)) ^ (h + 1) / (h + 1))
      (-log (1 - exp (-(θ * j)))) := fun j hj => Real.hasSum_pow_div_log_of_abs_lt_one <|
    (abs_of_pos (exp_pos _)).trans_lt <| exp_lt_one_iff.2 <| neg_lt_zero.2 <|
      mul_pos hθ (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => hs (h ▸ hj)))
  have hzeta : HasSum (fun h : ℕ => 1 / θ * (1 / ((h : ℝ) + 1) ^ 2)) (π ^ 2 / (6 * θ)) := by
    rw [show π ^ 2 / (6 * θ) = 1 / θ * (π ^ 2 / 6) by ring]
    simpa using ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).mul_left (1 / θ)
  refine hasSum_le (fun h => ?_) (hasSum_sum hterm) hzeta
  set y : ℝ := θ * (h + 1)
  have hq1 : exp (-y) < 1 := exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
  have hgeo := sum_le_hasSum (insert 0 s) (fun _ _ => by positivity)
    (hasSum_geometric_of_lt_one (exp_pos _).le hq1)
  rw [sum_insert hs, pow_zero] at hgeo
  have hq' : (1 - exp (-y))⁻¹ - 1 ≤ 1 / y := by
    have h1q : 0 < 1 - exp (-y) := sub_pos.2 hq1
    rw [inv_eq_one_div, div_sub_one h1q.ne', div_le_div_iff₀ h1q (by positivity)]
    linarith [show exp (-y) * (1 + y) ≤ 1 by real_log [add_one_le_exp y]]
  rw [← sum_div, sum_congr (s₁ := s) rfl fun j _ =>
    show exp (-(θ * (j : ℝ))) ^ (h + 1) = exp (-y) ^ j by real_log [y]]
  exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans_eq (by real_log [y])

/-- **Counting tuples of bounded weight by the generating function.** Let every coordinate have a
positive weight, with at most `m` coordinates of each weight. Then for every `θ > 0` there are at
most `exp (θ p + m π² / (6 θ))` tuples of total weight below `p`. -/
theorem card_le_exp_of_sum_mul_lt {ι : Type*} [Fintype ι] {w : ι → ℕ} (hw : ∀ i, 0 < w i)
    {m : ℕ} (hm : ∀ j, #{i | w i = j} ≤ m) {p : ℕ} {S : Finset (ι → ℕ)}
    (hS : ∀ β ∈ S, ∑ i, w i * β i < p) {θ : ℝ} (hθ : 0 < θ) :
    (#S : ℝ) ≤ exp (θ * p + m * (π ^ 2 / (6 * θ))) := by
  classical
  set x : ℝ := exp (-θ)
  have hx1 : x < 1 := exp_lt_one_iff.2 (neg_lt_zero.2 hθ)
  have h1 : (#S : ℝ) * x ^ p ≤ ∑ β ∈ S, x ^ (∑ i, w i * β i) := by
    simpa [nsmul_eq_mul] using sum_le_sum fun β hβ =>
      pow_le_pow_of_le_one (exp_pos _).le hx1.le (hS β hβ).le
  have h2 : ∑ β ∈ S, x ^ (∑ i, w i * β i) ≤ ∏ i, ∑ b ∈ range p, (x ^ w i) ^ b := by
    rw [prod_univ_sum]
    exact (sum_congr rfl fun _ _ => by simp only [← pow_mul, prod_pow_eq_pow_sum]).le.trans <|
      sum_le_sum_of_subset_of_nonneg (fun β hβ => Fintype.mem_piFinset.2 fun i => mem_range.2 <|
        (Nat.le_mul_of_pos_left _ (hw i)).trans_lt <|
          (single_le_sum (fun i _ => Nat.zero_le (w i * β i)) (mem_univ i)).trans_lt (hS β hβ))
        fun _ _ _ => by positivity
  have h3 : ∏ i, ∑ b ∈ range p, (x ^ w i) ^ b ≤ exp (∑ i, -log (1 - x ^ w i)) := by
    rw [exp_sum]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    have hy1 : x ^ w i < 1 := pow_lt_one₀ (exp_pos _).le hx1 (hw i).ne'
    rw [exp_neg, exp_log (sub_pos.2 hy1)]
    exact sum_le_hasSum _ (fun _ _ => by positivity)
      (hasSum_geometric_of_lt_one (by positivity) hy1)
  have h4 : ∑ i, -log (1 - x ^ w i) ≤ m * (π ^ 2 / (6 * θ)) := by
    have hnn (j : ℕ) : 0 ≤ -log (1 - x ^ j) := neg_nonneg.2 <| log_nonpos
      (sub_nonneg.2 (pow_le_one₀ (exp_pos _).le hx1.le)) (sub_le_self _ (by positivity))
    rw [sum_comp (fun j => -log (1 - x ^ j)) w]
    refine (sum_le_sum fun j _ => nsmul_le_nsmul_left (hnn j) (hm j)).trans ?_
    rw [← smul_sum, nsmul_eq_mul]
    simp_rw [show ∀ j : ℕ, x ^ j = exp (-(θ * j)) from fun j => by real_log [x]]
    exact mul_le_mul_of_nonneg_left
      (sum_neg_log_one_sub_exp_le hθ _ (by simpa using fun i => (hw i).ne')) (Nat.cast_nonneg m)
  exact ((le_div_iff₀ (by positivity)).2
    (((h1.trans h2).trans h3).trans (exp_le_exp.2 h4))).trans_eq
    (by real_log [x])

/-- **Counting tuples of bounded weight, natural-number form.** Let every coordinate have a
positive weight, with at most `m` coordinates of each weight. Then there are at most
`2 ^ (4 ⌊√(m p)⌋ + 4)` tuples of total weight below `p`: the generating-function bound at
`θ = √(m / p)`. -/
theorem card_le_two_pow_of_sum_mul_lt {ι : Type*} [Fintype ι] {w : ι → ℕ} (hw : ∀ i, 0 < w i)
    {m : ℕ} (hm : ∀ j, #{i | w i = j} ≤ m) {p : ℕ} {S : Finset (ι → ℕ)}
    (hS : ∀ β ∈ S, ∑ i, w i * β i < p) : #S ≤ 2 ^ (4 * Nat.sqrt (m * p) + 4) := by
  classical
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [eq_empty_of_forall_notMem fun β hβ => Nat.not_lt_zero _ (hS β hβ)]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have : IsEmpty ι := ⟨fun i => (card_pos.2 ⟨i, by simp⟩).ne' (Nat.le_zero.1 (hm (w i)))⟩
    exact (card_le_one_of_subsingleton S).trans Nat.one_le_two_pow
  have hab : √(m : ℝ) * √(p : ℝ) ≤ (Nat.sqrt (m * p) : ℝ) + 1 := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_le_left (by positivity)]
    exact_mod_cast (Nat.lt_succ_sqrt' (m * p)).le
  have hexp : √(m : ℝ) / √(p : ℝ) * p + m * (π ^ 2 / (6 * (√(m : ℝ) / √(p : ℝ)))) =
      √(m : ℝ) * √(p : ℝ) * (1 + π ^ 2 / 6) := by
    rw [show √(m : ℝ) / √(p : ℝ) * p = √(m : ℝ) * √(p : ℝ) by real_log,
      show m * (π ^ 2 / (6 * (√(m : ℝ) / √(p : ℝ)))) =
        √(m : ℝ) * √(p : ℝ) * (π ^ 2 / 6) by real_log]
    ring
  have hpi : 1 + π ^ 2 / 6 ≤ 4 * log 2 := by nlinarith [pi_lt_d2, pi_pos, log_two_gt_d9]
  exact_mod_cast ((card_le_exp_of_sum_mul_lt hw hm hS
    (by positivity : 0 < √(m : ℝ) / √(p : ℝ))).trans
    (by real_log) : (#S : ℝ) ≤ (2 : ℝ) ^ (4 * Nat.sqrt (m * p) + 4))

end Cslib
