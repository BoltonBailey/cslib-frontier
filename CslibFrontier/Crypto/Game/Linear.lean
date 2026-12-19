/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.ToReal

/-!
# Linear, scaled, and support-lifted bounds for game probabilities and advantages

Security reductions repeatedly convert `ℝ≥0∞` acceptance-probability bounds back to `ℝ≥0`
`Game.succProbability` bounds, lift pointwise monotonic and union inequalities on second-stage
games across a common first-stage distribution `μ : PMF α`, transfer signed success-probability
scaling or one-sided lower/upper bounds directly into `Game.advantage`, and average pointwise
affine advantage bounds over `μ.support`.

This module packages those transfers directly on `Game.succProbability` and `Game.advantage`,
avoiding repeated `ENNReal.toNNReal_mono` / `PMF.apply_ne_top` / `PMF.bind_apply` / `tsum` /
`NNReal.eq` / `le_abs_self` boilerplate.

## Main results

* `Cslib.Crypto.Game.succProbability_le_iff_apply_true_le`,
  `Cslib.Crypto.Game.le_succProbability_iff_le_apply_true`: exact equivalence between `ℝ≥0`
  `succProbability` bounds and `ℝ≥0∞` acceptance-probability bounds.
* `Cslib.Crypto.Game.succProbability_bind_mono_on_support`,
  `Cslib.Crypto.Game.succProbability_bind_le_add_on_support`: pointwise monotonic and two-game
  union bounds on `μ.support` lift across `PMF.bind`.
* `Cslib.Crypto.Game.succProbability_bind_gap`: signed success-probability gaps with a common
  factor on `μ.support` average across `PMF.bind`.
* `Cslib.Crypto.Game.advantage_eq_mul_of_sub_eq`: a nonnegative multiple between signed
  success-probability gaps yields the matching `ℝ≥0` `Game.advantage` scaling equality.
* `Cslib.Crypto.Game.tsub_le_advantage_of_le`, `Cslib.Crypto.Game.sub_le_coe_advantage_of_le`,
  `Cslib.Crypto.Game.advantage_eq_tsub_of_le`: `ℝ≥0` and `ℝ` lower bounds and exact difference
  characterization for `Game.advantage` from `Game.succProbability` comparisons.
* `Cslib.Crypto.Game.coe_advantage_bind_le_affine_tsum`: pointwise affine advantage bounds over
  `μ.support` average into an affine expected-error bound.
* `Cslib.Crypto.Game.advantage_bind_split_bad`: bad-event and `good`-filter decomposition for two
  two-stage games agreeing outside `bad ∨ good`.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped ENNReal NNReal

/-- Bounding `g.succProbability ≤ c` in `ℝ≥0` is equivalent to bounding `g true ≤ c` in `ℝ≥0∞`. -/
theorem succProbability_le_iff_apply_true_le {g : Game} {c : ℝ≥0} :
    g.succProbability ≤ c ↔ g true ≤ (c : ℝ≥0∞) := by
  rw [← ENNReal.coe_le_coe, coe_succProbability_ennreal]

/-- Bounding `c ≤ g.succProbability` in `ℝ≥0` is equivalent to bounding `c ≤ g true` in `ℝ≥0∞`. -/
theorem le_succProbability_iff_le_apply_true {g : Game} {c : ℝ≥0} :
    c ≤ g.succProbability ↔ (c : ℝ≥0∞) ≤ g true := by
  rw [← ENNReal.coe_le_coe, coe_succProbability_ennreal]

/-- Pointwise monotonicity of `Game.succProbability` on `μ.support` lifts across `PMF.bind`. -/
theorem succProbability_bind_mono_on_support {α : Type*} (μ : PMF α) {f g : α → Game}
    (h : ∀ a ∈ μ.support, succProbability (f a) ≤ succProbability (g a)) :
    succProbability (μ.bind f) ≤ succProbability (μ.bind g) := by
  rw [← ENNReal.coe_le_coe, coe_succProbability_ennreal, coe_succProbability_ennreal]
  refine Probability.PMF.bind_apply_mono_on_support μ true fun a ha => ?_
  simpa only [coe_succProbability_ennreal] using ENNReal.coe_le_coe.mpr (h a ha)

/-- Pointwise two-game union bounds on `μ.support` lift across `PMF.bind` directly on
`Game.succProbability`. -/
theorem succProbability_bind_le_add_on_support {α : Type*} (μ : PMF α) {f g₁ g₂ : α → Game}
    (h : ∀ a ∈ μ.support,
      succProbability (f a) ≤ succProbability (g₁ a) + succProbability (g₂ a)) :
    succProbability (μ.bind f) ≤ succProbability (μ.bind g₁) + succProbability (μ.bind g₂) := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, coe_succProbability_ennreal,
    coe_succProbability_ennreal, coe_succProbability_ennreal]
  refine Probability.PMF.bind_apply_le_add_on_support μ true fun a ha => ?_
  simpa only [ENNReal.coe_add, coe_succProbability_ennreal] using ENNReal.coe_le_coe.mpr (h a ha)

/-- If the signed success-probability gap of `(g₀, g₁)` equals a nonnegative multiple `c` of the
signed gap of `(h₀, h₁)`, then `advantage g₀ g₁ = c * advantage h₀ h₁`. -/
theorem advantage_eq_mul_of_sub_eq {g₀ g₁ h₀ h₁ : Game} {c : ℝ≥0}
    (h : (g₀.succProbability : ℝ) - g₁.succProbability =
      (c : ℝ) * ((h₀.succProbability : ℝ) - h₁.succProbability)) :
    advantage g₀ g₁ = c * advantage h₀ h₁ := by
  apply NNReal.eq
  rw [NNReal.coe_mul, coe_advantage, coe_advantage, h, abs_mul, abs_of_nonneg c.coe_nonneg]

/-- Lower bound `a - b ≤ advantage g₁ g₂` in `ℝ≥0` from `a ≤ g₁.succProbability` and
`g₂.succProbability ≤ b`. -/
theorem tsub_le_advantage_of_le {g₁ g₂ : Game} {a b : ℝ≥0}
    (h₁ : a ≤ g₁.succProbability) (h₂ : g₂.succProbability ≤ b) :
    a - b ≤ advantage g₁ g₂ := by
  rw [advantage, NNReal.nnDist_eq]
  exact (tsub_le_tsub h₁ h₂).trans (le_max_left _ _)

/-- Real-valued advantage lower bound: if `a ≤ g₁.succProbability` and `g₂.succProbability ≤ b`,
then `a - b ≤ (advantage g₁ g₂ : ℝ)`. -/
theorem sub_le_coe_advantage_of_le {g₁ g₂ : Game} {a b : ℝ}
    (h₁ : a ≤ g₁.succProbability) (h₂ : (g₂.succProbability : ℝ) ≤ b) :
    a - b ≤ advantage g₁ g₂ := by
  rw [coe_advantage]
  exact (sub_le_sub h₁ h₂).trans (le_abs_self _)

/-- When `g₂.succProbability ≤ g₁.succProbability`, `advantage g₁ g₂` is their truncated
difference `g₁.succProbability - g₂.succProbability`. -/
theorem advantage_eq_tsub_of_le {g₁ g₂ : Game}
    (h : g₂.succProbability ≤ g₁.succProbability) :
    advantage g₁ g₂ = g₁.succProbability - g₂.succProbability := by
  rw [advantage, NNReal.nnDist_eq, tsub_eq_zero_of_le h, max_eq_left zero_le]

/-- **Expected affine advantage**: if the distinguishing advantage on every supported first-stage
outcome `a ∈ μ.support` is bounded by an affine error `b + c * err a`, then the bound averages to
`b + c * ∑' a, μ a * err a`. -/
theorem coe_advantage_bind_le_affine_tsum {α : Type*} (μ : PMF α) (f g : α → Game)
    {err : α → ℝ≥0∞} {b c : ℝ≥0∞}
    (h : ∀ a ∈ μ.support, (advantage (f a) (g a) : ℝ≥0∞) ≤ b + c * err a) :
    (advantage (μ.bind f) (μ.bind g) : ℝ≥0∞) ≤ b + c * ∑' a, μ a * err a := by
  refine (coe_advantage_bind_le_tsum μ f g).trans ?_
  refine (Probability.PMF.tsum_mul_mono_support μ fun a ha =>
    (h a ha).trans_eq (add_comm _ _)).trans_eq ?_
  exact (Probability.PMF.tsum_mul_affine μ err c b).trans (add_comm _ _)

/-- Signed success-probability gaps that hold with a common factor on `μ.support` average to the
same signed gap for the two-stage games `μ.bind ·`. -/
theorem succProbability_bind_gap {ι : Type*} (μ : PMF ι) (g₀ g₁ h₀ h₁ : ι → Game)
    (c : ℝ) (h : ∀ r ∈ μ.support, (succProbability (g₀ r) : ℝ) - succProbability (g₁ r) =
      c * ((succProbability (h₀ r) : ℝ) - succProbability (h₁ r))) :
    (succProbability (μ.bind g₀) : ℝ) - succProbability (μ.bind g₁) =
      c * ((succProbability (μ.bind h₀) : ℝ) - succProbability (μ.bind h₁)) := by
  have hsum (g : ι → Game) : Summable fun r => (μ r).toReal * (g r true).toReal :=
    (Probability.PMF.summable_toReal μ).of_nonneg_of_le (fun _ => by positivity)
      fun r => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Probability.PMF.toReal_apply_le_one _ _)
  simp only [coe_succProbability, Probability.PMF.bind_apply_toReal_tsum] at h ⊢
  rw [← (hsum g₀).tsum_sub (hsum g₁), ← (hsum h₀).tsum_sub (hsum h₁), ← tsum_mul_left]
  refine tsum_congr fun r => ?_
  by_cases hr : μ r = 0
  · simp [hr]
  · rw [← mul_sub, ← mul_sub, h r ((PMF.mem_support_iff μ r).mpr hr)]
    ring

/-- General cancellation-and-bad-event lemma: when two games `f` and `g` over a common prefix `μ`
agree whenever `¬ bad a ∧ ¬ good a`, their advantage is bounded by `Pr[bad]` plus the advantage
of the `good`-filtered games. -/
theorem advantage_bind_split_bad {α : Type*} (μ : PMF α) (bad good : α → Bool)
    (f g : α → Game) (hagree : ∀ a, bad a = false → good a = false → f a = g a) :
    advantage (μ.bind f) (μ.bind g) ≤
      succProbability (μ.bind fun a => PMF.pure (bad a)) +
        advantage (μ.bind fun a => if good a then f a else PMF.pure false)
          (μ.bind fun a => if good a then g a else PMF.pure false) := by
  let m : α → Game := fun a => if good a then f a else g a
  refine (advantage_triangle (μ.bind f) (μ.bind m) (μ.bind g)).trans (add_le_add ?_ ?_)
  · exact advantage_bind_le_succProbability_bind μ f m (fun a => PMF.pure (bad a)) fun a => by
      cases hg : good a
      · cases hb : bad a
        · simp [m, hg, hagree a hb hg]
        · simp only [m, hg, Bool.false_eq_true, ↓reduceIte, PMF.pure_apply_self]
          exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
      · simp [m, hg]
  · refine le_of_eq (by
      simpa only [one_mul] using advantage_eq_mul_of_sub_eq (c := 1) <|
        succProbability_bind_gap μ m g (fun a => if good a then f a else PMF.pure false)
          (fun a => if good a then g a else PMF.pure false) 1 fun a _ => by
            cases hg : good a <;> simp [m, hg])

end Cslib.Crypto.Game
