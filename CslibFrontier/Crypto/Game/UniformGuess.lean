/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Guessing an independent uniform secret

A predictor whose view is independent of a uniformly random secret `s : α` guesses `s` with
probability exactly `(Fintype.card α)⁻¹`, whatever the view distribution and the randomized
predictor are. Concrete unpredictability bounds reduce to this statement once the secret has been
separated from the adversary's view.

## Main results

* `Cslib.Crypto.Game.succProbability_bind_uniformOfFintype_decide_eq`: exact success probability
  `(Fintype.card α)⁻¹` of guessing a uniform secret from an independent view.
* `Cslib.Crypto.Game.succProbability_bind_uniform_le_inv_add`: split out an exceptional point `a₀`
  from a uniform `Fintype` game mixture at cost `(Fintype.card α)⁻¹`.
* `Cslib.Crypto.Game.advantage_uniformOfFintype_single_vs_pair_eq_nnDist`,
  `Cslib.Crypto.Game.advantage_uniformOfFintype_single_vs_pair_eq`: exact distinguishing advantage
  between a single-draw equality test and an independent two-draw equality test on `α`.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped ENNReal NNReal

/-- Guessing a uniform draw `s ← PMF.uniformOfFintype α` from an independent auxiliary view
`v ← μ` succeeds with exact probability `(Fintype.card α : ℝ≥0)⁻¹`. -/
theorem succProbability_bind_uniformOfFintype_decide_eq {α β : Type} [Fintype α] [Nonempty α]
    [DecidableEq α] (μ : PMF β) (A : β → PMF α) :
    succProbability
      (μ.bind fun v => (PMF.uniformOfFintype α).bind fun s =>
        (A v).map fun s' => decide (s' = s)) = (Fintype.card α : ℝ≥0)⁻¹ := by
  have htrue :
      (μ.bind fun v => (PMF.uniformOfFintype α).bind fun s =>
        (A v).map fun s' => decide (s' = s)) true = (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply]
    have hinner (v : β) :
        ((PMF.uniformOfFintype α).bind fun s =>
          (A v).map fun s' => decide (s' = s)) true = (Fintype.card α : ℝ≥0∞)⁻¹ := by
      change ((PMF.uniformOfFintype α).bind fun s =>
        (A v).bind fun s' => PMF.pure (decide (s' = s))) true = _
      rw [PMF.bind_comm, PMF.bind_apply]
      simp_rw [Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true,
        ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [succProbability, htrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- Distinguishing advantage between testing one draw from `PMF.uniformOfFintype α` for equality
with `a₀` and testing two independent uniform draws for `(a₁, b₁)` equals
`nnDist (|α|⁻¹) (|α|⁻¹ * |α|⁻¹)`. -/
theorem advantage_uniformOfFintype_single_vs_pair_eq_nnDist {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] (a₀ a₁ b₁ : α) :
    advantage ((PMF.uniformOfFintype α).map fun a => decide (a = a₀))
      ((PMF.uniformOfFintype α).bind fun a =>
        (PMF.uniformOfFintype α).map fun b => decide (a = a₁) && decide (b = b₁)) =
      nnDist (Fintype.card α : ℝ≥0)⁻¹
        ((Fintype.card α : ℝ≥0)⁻¹ * (Fintype.card α : ℝ≥0)⁻¹) := by
  have h1 : succProbability ((PMF.uniformOfFintype α).map fun a => decide (a = a₀)) =
      (Fintype.card α : ℝ≥0)⁻¹ := by
    rw [succProbability, Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  have h2 : succProbability ((PMF.uniformOfFintype α).bind fun a =>
      (PMF.uniformOfFintype α).map fun b => decide (a = a₁) && decide (b = b₁)) =
      (Fintype.card α : ℝ≥0)⁻¹ * (Fintype.card α : ℝ≥0)⁻¹ := by
    have h := Probability.PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true
      (PMF.uniformOfFintype α) (PMF.uniformOfFintype α) a₁ b₁
    simp only [PMF.uniformOfFintype_apply] at h
    ennreal_to_nnreal [succProbability] using h
  rw [advantage, h1, h2]

/-- Distinguishing advantage between testing one draw from `PMF.uniformOfFintype α` for equality
with `a₀` and testing two independent uniform draws for `(a₁, b₁)` equals
`(|α| - 1) / |α| ^ 2`. -/
theorem advantage_uniformOfFintype_single_vs_pair_eq {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] (a₀ a₁ b₁ : α) :
    advantage ((PMF.uniformOfFintype α).map fun a => decide (a = a₀))
      ((PMF.uniformOfFintype α).bind fun a =>
        (PMF.uniformOfFintype α).map fun b => decide (a = a₁) && decide (b = b₁)) =
      ((Fintype.card α - 1 : ℕ) : ℝ≥0) / (Fintype.card α : ℝ≥0) ^ 2 := by
  rw [advantage_uniformOfFintype_single_vs_pair_eq_nnDist]
  apply NNReal.coe_injective
  have hc : 1 ≤ Fintype.card α := Fintype.card_pos
  have hc0 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hle : (Fintype.card α : ℝ)⁻¹ * (Fintype.card α : ℝ)⁻¹ ≤ (Fintype.card α : ℝ)⁻¹ :=
    mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hc))
  rw [coe_nnDist, NNReal.dist_eq, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast,
    abs_of_nonneg (sub_nonneg.mpr hle)]
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, Nat.cast_sub hc, Nat.cast_one]
  field_simp [hc0]

/-- Split a uniform `Fintype` game-success expectation into an exceptional point `a₀`
(contributing at most `(Fintype.card α)⁻¹`) plus a pointwise `ℝ≥0` bound on all other elements. -/
theorem succProbability_bind_uniform_le_inv_add {α : Type*} [Fintype α] [Nonempty α] (a₀ : α)
    (g : α → Game) (bound : α → ℝ≥0)
    (hrest : ∀ b : α, b ≠ a₀ → succProbability (g b) ≤ bound b) :
    succProbability ((PMF.uniformOfFintype α).bind g) ≤
      (Fintype.card α : ℝ≥0)⁻¹ + (Fintype.card α : ℝ≥0)⁻¹ * ∑ b : α, bound b := by
  classical
  rw [succProbability_uniform, div_eq_inv_mul, ← mul_one_add,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ a₀)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [add_comm]
  exact add_le_add (succProbability_le_one _)
    ((Finset.sum_le_sum fun b hb => hrest b (Finset.ne_of_mem_erase hb)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le))

end Cslib.Crypto.Game
