/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Majority votes over independent weighted trials

Repeat a trial independently under a finite probability distribution `q` (nonnegative weights
summing to `1`) where each trial errs with probability at most `1 / 3`. Weighting bad outcomes by
`2` gives expected trial weight at most `4 / 3`, so across `k` independent trials the probability
that at least `t` trials err is at most `(4 / 3) ^ k / 2 ^ t`. Specializing `(k, t)` yields both
the even-trial bound `(8 / 9) ^ r` for `2 * r` trials with at most `r` good outcomes
(`Cslib.sum_prod_le_of_card_filter_le`) and the odd-trial bound `(2 / 3) * (8 / 9) ^ m` for
`2 * m + 1` trials with at least `m + 1` errors (`Cslib.odd_majority_error_le`).

## Main results

* `Cslib.sum_prod_le_of_card_filter_le`: even-trial (`2 * r`) weighted majority tail bound
  `(8 / 9) ^ r`.
* `Cslib.odd_majority_error_le`: odd-trial (`2 * m + 1`) weighted majority tail bound
  `(2 / 3) * (8 / 9) ^ m`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 7.4][AroraBarak09]
-/

public section

namespace Cslib

open Finset

/-- The weight of an outcome in the `λ = 2` exponential-moment bound: `2` when bad (`P a`),
`1` otherwise. -/
private def errWeight {α : Type*} (P : α → Prop) [DecidablePred P] (a : α) : ℝ :=
  if P a then 2 else 1

private theorem errWeight_nonneg {α : Type*} (P : α → Prop) [DecidablePred P] (a : α) :
    0 ≤ errWeight P a := by
  unfold errWeight
  split_ifs <;> norm_num

/-- **Shared `λ = 2` exponential-moment tail bound** over `k` independent weighted trials: if each
trial satisfies `P` with probability at most `1 / 3`, then the probability that at least `t` of `k`
trials satisfy `P` satisfies `2 ^ t * Pr[#bad ≥ t] ≤ (4 / 3) ^ k`. -/
private theorem two_pow_mul_sum_prod_filter_ge_le {α : Type*} [Fintype α] (w : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) (P : α → Prop) [DecidablePred P]
    (hp : ∑ a, w a * (if P a then (1 : ℝ) else 0) ≤ 1 / 3) (k t : ℕ) :
    (2 : ℝ) ^ t * ∑ τ : Fin k → α with t ≤ (univ.filter fun j => P (τ j)).card, ∏ j, w (τ j) ≤
      (4 / 3 : ℝ) ^ k := by
  have hsingle : ∑ a, w a * errWeight P a ≤ 4 / 3 := by
    have hsplit : ∀ a, w a * errWeight P a = w a + w a * (if P a then (1 : ℝ) else 0) :=
      fun a => by unfold errWeight; split_ifs <;> ring
    simp_rw [hsplit, sum_add_distrib, hw1]
    linarith
  have hmean₀ : 0 ≤ ∑ a, w a * errWeight P a :=
    sum_nonneg fun a _ => mul_nonneg (hw0 a) (errWeight_nonneg P a)
  calc (2 : ℝ) ^ t *
        ∑ τ : Fin k → α with t ≤ (univ.filter fun j => P (τ j)).card, ∏ j, w (τ j)
      ≤ ∑ τ : Fin k → α with t ≤ (univ.filter fun j => P (τ j)).card,
          ∏ j, (w (τ j) * errWeight P (τ j)) := by
        rw [mul_sum]
        refine sum_le_sum fun τ hτ => ?_
        rw [prod_mul_distrib, mul_comm]
        have h2 : (2 : ℝ) ^ t ≤ ∏ j : Fin k, errWeight P (τ j) := by
          simp only [errWeight, prod_ite, prod_const, one_pow, mul_one]
          exact pow_le_pow_right₀ (by norm_num) (mem_filter.mp hτ).2
        exact mul_le_mul_of_nonneg_left h2 (prod_nonneg fun j _ => hw0 _)
    _ ≤ ∑ τ : Fin k → α, ∏ j, (w (τ j) * errWeight P (τ j)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun τ _ _ =>
          prod_nonneg fun j _ => mul_nonneg (hw0 _) (errWeight_nonneg P _)
    _ = (∑ a, w a * errWeight P a) ^ k :=
        (Fintype.sum_pow (fun a => w a * errWeight P a) k).symm
    _ ≤ (4 / 3 : ℝ) ^ k := pow_le_pow_left₀ hmean₀ hsingle k

/-- **Majority votes over independent trials.** If each trial is good with probability at least
`2 / 3`, then at most half of `2 r` independent trials are good with probability at most
`(8 / 9) ^ r`. -/
theorem sum_prod_le_of_card_filter_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hsum : ∑ ω, q ω = 1)
    (G : Finset Ω) (hG : 2 ≤ 3 * ∑ ω ∈ G, q ω) (r : ℕ) :
    ∑ ω : Fin (2 * r) → Ω with (univ.filter fun i => ω i ∈ G).card ≤ r, ∏ i, q (ω i) ≤
      (8 / 9) ^ r := by
  have hp : ∑ a : Ω, q a * (if a ∉ G then (1 : ℝ) else 0) ≤ 1 / 3 := by
    have h := sum_filter_add_sum_filter_not (univ : Finset Ω) (fun a => a ∈ G) q
    simp only [mul_ite, mul_one, mul_zero, sum_ite, sum_const_zero, add_zero,
      filter_mem_eq_inter, univ_inter, hsum] at h ⊢
    linarith
  have hcore := two_pow_mul_sum_prod_filter_ge_le q hq hsum (fun a => a ∉ G) hp (2 * r) r
  have hfilt : (univ.filter fun ω : Fin (2 * r) → Ω =>
      (univ.filter fun i => ω i ∈ G).card ≤ r) =
      (univ.filter fun ω : Fin (2 * r) → Ω =>
        r ≤ (univ.filter fun i => ω i ∉ G).card) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * r))))
      (fun i => ω i ∈ G)
    rw [card_univ, Fintype.card_fin] at this
    omega
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  rw [← mul_le_mul_iff_of_pos_left h2r, hfilt]
  exact hcore.trans_eq (by rw [pow_mul, ← mul_pow]; norm_num)

/-- **Odd-trial majority amplification for finite weighted distributions**: if a single trial errs
(`P a`) with probability at most `1 / 3` under nonnegative weights `w` summing to `1`, then across
`2 * m + 1` independent trials at least `m + 1` trials err with probability at most
`(2 / 3) * (8 / 9) ^ m`. -/
theorem odd_majority_error_le {α : Type*} [Fintype α] (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : α, w a = 1) (P : α → Prop) [DecidablePred P]
    (hp : ∑ a : α, w a * (if P a then (1 : ℝ) else 0) ≤ 1 / 3) (m : ℕ) :
    ∑ τ : Fin (2 * m + 1) → α, (∏ j : Fin (2 * m + 1), w (τ j)) *
        (if m + 1 ≤ (Finset.univ.filter fun j : Fin (2 * m + 1) => P (τ j)).card
          then (1 : ℝ) else 0) ≤
      (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ m := by
  have hcore := two_pow_mul_sum_prod_filter_ge_le w hw0 hw1 P hp (2 * m + 1) (m + 1)
  have hsum_eq :
      ∑ τ : Fin (2 * m + 1) → α, (∏ j : Fin (2 * m + 1), w (τ j)) *
          (if m + 1 ≤ (univ.filter fun j : Fin (2 * m + 1) => P (τ j)).card
            then (1 : ℝ) else 0) =
      ∑ τ : Fin (2 * m + 1) → α with
        m + 1 ≤ (univ.filter fun j => P (τ j)).card, ∏ j, w (τ j) := by
    simp only [mul_ite, mul_one, mul_zero, sum_ite, sum_const_zero, add_zero]
  have h2pos : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  rw [← mul_le_mul_iff_of_pos_left h2pos, hsum_eq]
  refine hcore.trans_eq ?_
  rw [pow_succ, pow_succ, pow_mul, show (4 / 3 : ℝ) ^ 2 = 2 * (8 / 9) by norm_num, mul_pow]
  ring

end Cslib
