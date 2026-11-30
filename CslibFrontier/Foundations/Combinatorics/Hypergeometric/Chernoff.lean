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

import CslibFrontier.Foundations.Combinatorics.Hypergeometric.Hoeffding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative Chernoff Bounds for Hypergeometric Sampling

This module establishes exponential-moment dominance and the multiplicative upper-tail Chernoff
inequality for uniform sampling without replacement from a finite universe.

## Main results

- `Cslib.Hypergeometric.hypergeometric_sum_exp_le`: exponential-moment dominance
  `∑_{T ∈ powersetCard ℓ univ} exp (t * |S ∩ T|) ≤ |α|.choose ℓ * exp (μ * (exp t - 1))`.
- `Cslib.Hypergeometric.without_replacement_chernoff`: multiplicative upper-tail Chernoff bound
  `#{T ∈ powersetCard ℓ univ | (1 + δ) * μ ≤ |S ∩ T|} ≤ |α|.choose ℓ * exp (-δ² μ / (2 + δ))`
  for every `δ ≥ 0`.
-/

public section

namespace Cslib.Hypergeometric

open Finset

/-- Exponential-moment dominance for sampling without replacement:
for any finite universe `α` of size `n > 0`, `ℓ ≤ n`, `S ⊆ univ`, and `t ≥ 0`,
`∑_{T ∈ powersetCard ℓ univ} exp (t * |S ∩ T|) ≤ n.choose ℓ * exp (μ * (exp t - 1))`,
where `μ = (ℓ / n) * |S|`. -/
theorem hypergeometric_sum_exp_le {α : Type*} [Fintype α] [DecidableEq α]
    {ℓ : ℕ} (S : Finset α) (hℓ : ℓ ≤ Fintype.card α) (hn : 0 < Fintype.card α)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ T ∈ (Finset.univ : Finset α).powersetCard ℓ,
      Real.exp (t * ((S ∩ T).card : ℝ)) ≤
      ((Fintype.card α).choose ℓ : ℝ) *
        Real.exp (((ℓ : ℝ) / Fintype.card α * S.card) * (Real.exp t - 1)) := by
  have hdom := hypergeometric_mgf_le_binomial_sample hℓ hn S ht
  rw [Finset.card_powersetCard, Finset.card_univ] at hdom
  refine hdom.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  set p : ℝ := (S.card : ℝ) / Fintype.card α
  set u : ℝ := Real.exp t - 1
  have hu : 0 ≤ u := sub_nonneg.mpr (Real.one_le_exp ht)
  have hbase_eq : 1 - p + p * Real.exp t = 1 + p * u := by dsimp only [u]; ring
  have hstep : 1 + p * u ≤ Real.exp (p * u) := by linarith [Real.add_one_le_exp (p * u)]
  calc (1 - p + p * Real.exp t) ^ ℓ
      = (1 + p * u) ^ ℓ := by rw [hbase_eq]
    _ ≤ Real.exp (p * u) ^ ℓ := pow_le_pow_left₀ (by positivity) hstep ℓ
    _ = Real.exp ((ℓ : ℝ) * (p * u)) := by rw [← Real.exp_natCast_mul]
    _ = Real.exp (((ℓ : ℝ) / Fintype.card α * S.card) * u) := by congr 1; simp only [p]; ring

/-- Multiplicative upper-tail Chernoff bound for sampling without replacement:
for a finite universe `α` of size `n > 0`, `ℓ ≤ n`, `S ⊆ univ`, `μ = (ℓ / n) * |S|`, and `δ ≥ 0`,
the number of `ℓ`-element subsets `T ⊆ univ` with `|S ∩ T| ≥ (1 + δ) * μ` is at most
`n.choose ℓ * exp (-δ² μ / (2 + δ))`. -/
theorem without_replacement_chernoff {α : Type*} [Fintype α] [DecidableEq α]
    {ℓ : ℕ} (S : Finset α) (hn : 0 < Fintype.card α) (hℓ : ℓ ≤ Fintype.card α)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let Ω := (Finset.univ : Finset α).powersetCard ℓ
    let μ : ℝ := ((ℓ : ℝ) / Fintype.card α) * S.card
    ((Ω.filter fun T ↦ (1 + δ) * μ ≤ ((S ∩ T).card : ℝ)).card : ℝ) ≤
      ((Fintype.card α).choose ℓ : ℝ) * Real.exp (-(δ ^ 2 * μ / (2 + δ))) := by
  intro Ω μ
  let t : ℝ := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have hexpt : Real.exp t = 1 + δ := Real.exp_log (by linarith)
  have hmarkov : ((Ω.filter fun T ↦ (1 + δ) * μ ≤ ((S ∩ T).card : ℝ)).card : ℝ) *
      Real.exp (t * ((1 + δ) * μ)) ≤
      ∑ T ∈ Ω, Real.exp (t * ((S ∩ T).card : ℝ)) := by
    calc
      ((Ω.filter fun T ↦ (1 + δ) * μ ≤ ((S ∩ T).card : ℝ)).card : ℝ) *
          Real.exp (t * ((1 + δ) * μ))
        = ∑ _T ∈ Ω.filter fun T ↦ (1 + δ) * μ ≤ ((S ∩ T).card : ℝ),
            Real.exp (t * ((1 + δ) * μ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ Ω.filter fun T ↦ (1 + δ) * μ ≤ ((S ∩ T).card : ℝ),
            Real.exp (t * ((S ∩ T).card : ℝ)) :=
          Finset.sum_le_sum fun T hT ↦ Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hT).2 ht)
      _ ≤ ∑ T ∈ Ω, Real.exp (t * ((S ∩ T).card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            le_of_lt (Real.exp_pos _)
  have hmgf := hypergeometric_sum_exp_le S hℓ hn ht
  rw [hexpt, add_sub_cancel_left] at hmgf
  have hcomb : ((Ω.filter fun T ↦ (1 + δ) * μ ≤ ((S ∩ T).card : ℝ)).card : ℝ) *
      Real.exp (t * ((1 + δ) * μ)) ≤ ((Fintype.card α).choose ℓ : ℝ) * Real.exp (μ * δ) :=
    hmarkov.trans hmgf
  have hpos : 0 < Real.exp (t * ((1 + δ) * μ)) := Real.exp_pos _
  rw [← le_div_iff₀ hpos, mul_div_assoc, ← Real.exp_sub] at hcomb
  refine hcomb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  have hμ0 : 0 ≤ μ := by positivity
  calc μ * δ - t * ((1 + δ) * μ)
      = μ * (δ - (1 + δ) * Real.log (1 + δ)) := by dsimp only [t]; ring
    _ ≤ μ * (δ - (1 + δ) * (2 * δ / (δ + 2))) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left
          (mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg hδ) (by linarith)) δ) hμ0
    _ = -(δ ^ 2 * μ / (2 + δ)) := by
        have : (0 : ℝ) < 2 + δ := by linarith
        field_simp
        ring

end Cslib.Hypergeometric
