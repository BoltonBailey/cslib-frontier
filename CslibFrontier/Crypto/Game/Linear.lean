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
* `Cslib.Crypto.Game.advantage_bind_split_bad_on_support`,
  `Cslib.Crypto.Game.advantage_bind_split_bad`: bad-event and `good`-filter decomposition for two
  two-stage games agreeing (on `μ.support` or everywhere) outside `bad ∨ good`.
* `Cslib.Crypto.Game.advantage_bind_le_mul_add_of_gap`: pointwise signed gap bounds over
  `μ.support` average into `advantage (μ.bind g₀) (μ.bind g₁) ≤`
  `c * advantage (μ.bind h₀) (μ.bind h₁) + ε`.
* `Cslib.Crypto.Game.advantage_map_fst_eq_mask_bad`: masking a Boolean game pair by `!bad`
  preserves `Game.advantage` when both games agree on accepting while `bad` holds.
* `Cslib.Crypto.Game.advantage_bind_le_succProbability_bind_on_support`: pointwise bounds
  `advantage (g₁ x) (g₂ x) ≤ succProbability (e x)` over `μ.support` lift across `PMF.bind`.
* `Cslib.Crypto.Game.advantage_bind_le_bad_add`: pointwise signed-gap difference bounds
  `|(f₀ a - f₁ a) - (g₀ a - g₁ a)| ≤ succProbability (e a)` over `μ.support` lift across
  `PMF.bind` into `advantage (μ.bind f₀) (μ.bind f₁) ≤`
  `succProbability (μ.bind e) + advantage (μ.bind g₀) (μ.bind g₁)`.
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

/-- Support-restricted bad-event split: when two games `f` and `g` over a common prefix `μ` agree
on every supported `a ∈ μ.support` with `bad a = false` and `good a = false`, their distinguishing
advantage is bounded by `Pr[bad]` plus the advantage of the `good`-filtered games. -/
theorem advantage_bind_split_bad_on_support {α : Type*} (μ : PMF α) (bad good : α → Bool)
    (f g : α → Game)
    (hagree : ∀ a ∈ μ.support, bad a = false → good a = false → f a = g a) :
    advantage (μ.bind f) (μ.bind g) ≤
      succProbability (μ.bind fun a => PMF.pure (bad a)) +
        advantage (μ.bind fun a => if good a then f a else PMF.pure false)
          (μ.bind fun a => if good a then g a else PMF.pure false) := by
  let m : α → Game := fun a => if good a then f a else g a
  have hBound (h₁ h₂ : α → Game)
      (hEq : ∀ a ∈ μ.support, bad a = false → good a = false → h₁ a = h₂ a)
      (hGood : ∀ a, good a = true → h₁ a = h₂ a) :
      succProbability (μ.bind h₁) ≤
        succProbability (μ.bind h₂) + succProbability (μ.bind fun a => PMF.pure (bad a)) :=
    succProbability_bind_le_add_on_support μ fun a ha => by
      cases hg : good a
      · cases hb : bad a
        · simp [hEq a ha hb hg]
        · simp only [succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
          exact (succProbability_le_one _).trans le_add_self
      · simp [hGood a hg]
  have h1 : advantage (μ.bind f) (μ.bind m) ≤
      succProbability (μ.bind fun a => PMF.pure (bad a)) := by
    rw [advantage, NNReal.nnDist_eq]
    exact max_le
      (tsub_le_iff_left.mpr (hBound f m (fun a ha hb hg => by simp [m, hg, hagree a ha hb hg])
        (fun a hg => by simp [m, hg])))
      (tsub_le_iff_left.mpr (hBound m f (fun a ha hb hg => by simp [m, hg, hagree a ha hb hg])
        (fun a hg => by simp [m, hg])))
  have h2 : advantage (μ.bind m) (μ.bind g) =
      advantage (μ.bind fun a => if good a then f a else PMF.pure false)
        (μ.bind fun a => if good a then g a else PMF.pure false) := by
    simpa only [one_mul] using advantage_eq_mul_of_sub_eq (c := 1) <|
      succProbability_bind_gap μ m g (fun a => if good a then f a else PMF.pure false)
        (fun a => if good a then g a else PMF.pure false) 1 fun a _ => by
          cases hg : good a <;> simp [m, hg]
  exact (advantage_triangle (μ.bind f) (μ.bind m) (μ.bind g)).trans (add_le_add h1 (le_of_eq h2))

/-- General cancellation-and-bad-event lemma: when two games `f` and `g` over a common prefix `μ`
agree whenever `¬ bad a ∧ ¬ good a`, their advantage is bounded by `Pr[bad]` plus the advantage
of the `good`-filtered games. -/
theorem advantage_bind_split_bad {α : Type*} (μ : PMF α) (bad good : α → Bool)
    (f g : α → Game) (hagree : ∀ a, bad a = false → good a = false → f a = g a) :
    advantage (μ.bind f) (μ.bind g) ≤
      succProbability (μ.bind fun a => PMF.pure (bad a)) +
        advantage (μ.bind fun a => if good a then f a else PMF.pure false)
          (μ.bind fun a => if good a then g a else PMF.pure false) :=
  advantage_bind_split_bad_on_support μ bad good f g fun a _ => hagree a

/-- Pointwise signed success-probability gap bounds
`|(g₀ r - g₁ r) - c * (h₀ r - h₁ r)| ≤ ε` over `μ.support` average into an `ℝ≥0` advantage bound
`advantage (μ.bind g₀) (μ.bind g₁) ≤ c * advantage (μ.bind h₀) (μ.bind h₁) + ε`. -/
theorem advantage_bind_le_mul_add_of_gap {ι : Type*} (μ : PMF ι) (g₀ g₁ h₀ h₁ : ι → Game)
    (c ε : ℝ≥0)
    (h : ∀ r ∈ μ.support,
      |(succProbability (g₀ r) : ℝ) - succProbability (g₁ r) -
        (c : ℝ) * ((succProbability (h₀ r) : ℝ) - succProbability (h₁ r))| ≤ ε) :
    advantage (μ.bind g₀) (μ.bind g₁) ≤ c * advantage (μ.bind h₀) (μ.bind h₁) + ε := by
  have hsum (g : ι → Game) : Summable fun r => (μ r).toReal * (g r true).toReal :=
    (Probability.PMF.summable_toReal μ).of_nonneg_of_le (fun _ => by positivity) fun r =>
      mul_le_of_le_one_right ENNReal.toReal_nonneg (Probability.PMF.toReal_apply_le_one _ _)
  have hdiff :
      (succProbability (μ.bind g₀) : ℝ) - succProbability (μ.bind g₁) -
        (c : ℝ) * ((succProbability (μ.bind h₀) : ℝ) - succProbability (μ.bind h₁)) =
      ∑' r, (μ r).toReal *
        ((succProbability (g₀ r) : ℝ) - succProbability (g₁ r) -
          (c : ℝ) * ((succProbability (h₀ r) : ℝ) - succProbability (h₁ r))) := by
    simp only [coe_succProbability, Probability.PMF.bind_apply_toReal_tsum]
    rw [← (hsum g₀).tsum_sub (hsum g₁), ← (hsum h₀).tsum_sub (hsum h₁), ← tsum_mul_left,
      ← ((hsum g₀).sub (hsum g₁)).tsum_sub (((hsum h₀).sub (hsum h₁)).mul_left _)]
    exact tsum_congr fun _ => by ring
  have hterm (r : ι) :
      ‖(μ r).toReal *
        ((succProbability (g₀ r) : ℝ) - succProbability (g₁ r) -
          (c : ℝ) * ((succProbability (h₀ r) : ℝ) - succProbability (h₁ r)))‖ ≤
        (μ r).toReal * (ε : ℝ) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    by_cases hr : μ r = 0
    · simp [hr]
    · exact mul_le_mul_of_nonneg_left (h r ((PMF.mem_support_iff μ r).mpr hr))
        ENNReal.toReal_nonneg
  have hsn : Summable fun r =>
      ‖(μ r).toReal *
        ((succProbability (g₀ r) : ℝ) - succProbability (g₁ r) -
          (c : ℝ) * ((succProbability (h₀ r) : ℝ) - succProbability (h₁ r)))‖ :=
    ((Probability.PMF.summable_toReal μ).mul_right (ε : ℝ)).of_nonneg_of_le
      (fun _ => norm_nonneg _) hterm
  have hbound :
      |(succProbability (μ.bind g₀) : ℝ) - succProbability (μ.bind g₁) -
        (c : ℝ) * ((succProbability (μ.bind h₀) : ℝ) - succProbability (μ.bind h₁))| ≤ ε := by
    rw [hdiff, ← Real.norm_eq_abs]
    calc ‖∑' r, _‖
      _ ≤ ∑' r, ‖_‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' r, (μ r).toReal * (ε : ℝ) :=
          hsn.tsum_le_tsum hterm ((Probability.PMF.summable_toReal μ).mul_right _)
      _ = ε := by rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul]
  have htri := abs_sub_abs_le_abs_sub
    ((succProbability (μ.bind g₀) : ℝ) - succProbability (μ.bind g₁))
    ((c : ℝ) * ((succProbability (μ.bind h₀) : ℝ) - succProbability (μ.bind h₁)))
  rw [abs_mul, abs_of_nonneg c.coe_nonneg] at htri
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, coe_advantage, coe_advantage]
  linarith

/-- Masking a Boolean game pair by `!bad` preserves `Game.advantage` whenever the two
distributions assign the same probability to accepting while `bad` holds. -/
theorem advantage_map_fst_eq_mask_bad {S : Type*} (μ₁ μ₂ : PMF (Bool × S)) (bad : S → Bool)
    (hbad : (μ₁.map fun p => p.1 && bad p.2) true = (μ₂.map fun p => p.1 && bad p.2) true) :
    advantage (μ₁.map Prod.fst) (μ₂.map Prod.fst) =
      advantage (μ₁.map fun p => p.1 && !bad p.2) (μ₂.map fun p => p.1 && !bad p.2) := by
  have hsplit (μ : PMF (Bool × S)) :
      (μ.map Prod.fst) true =
        (μ.map fun p => p.1 && !bad p.2) true + (μ.map fun p => p.1 && bad p.2) true := by
    rw [PMF.map_apply, PMF.map_apply, PMF.map_apply, ← tsum_add]
    refine tsum_congr fun ⟨b, s⟩ => ?_
    cases b <;> cases bad s <;> simp
  apply NNReal.eq
  rw [coe_advantage, coe_advantage, coe_succProbability, coe_succProbability,
    coe_succProbability, coe_succProbability, hsplit μ₁, hsplit μ₂,
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hbad]
  ring_nf

/-- Pointwise bounds `advantage (g₁ x) (g₂ x) ≤ succProbability (e x)` over `μ.support` average
into `advantage (μ.bind g₁) (μ.bind g₂) ≤ succProbability (μ.bind e)`. -/
theorem advantage_bind_le_succProbability_bind_on_support {α : Type*} (μ : PMF α)
    (g₁ g₂ e : α → Game)
    (hle : ∀ x ∈ μ.support, advantage (g₁ x) (g₂ x) ≤ succProbability (e x)) :
    advantage (μ.bind g₁) (μ.bind g₂) ≤ succProbability (μ.bind e) := by
  rw [← ENNReal.coe_le_coe, coe_succProbability_ennreal, PMF.bind_apply]
  simpa only [zero_add, one_mul, coe_succProbability_ennreal] using
    coe_advantage_bind_le_affine_tsum μ g₁ g₂ (b := 0) (c := 1) (err := fun x => e x true)
      fun x hx => by
        simpa only [zero_add, one_mul, coe_succProbability_ennreal] using
          ENNReal.coe_le_coe.mpr (hle x hx)

/-- Pointwise signed-gap difference bounds
`|(f₀ a - f₁ a) - (g₀ a - g₁ a)| ≤ succProbability (e a)` over `μ.support` lift across `PMF.bind`
to `advantage (μ.bind f₀) (μ.bind f₁) ≤`
`succProbability (μ.bind e) + advantage (μ.bind g₀) (μ.bind g₁)`. -/
theorem advantage_bind_le_bad_add {α : Type*} (μ : PMF α) (f₀ f₁ g₀ g₁ e : α → Game)
    (hpt : ∀ a ∈ μ.support,
      |(succProbability (f₀ a) : ℝ) - succProbability (f₁ a) -
        ((succProbability (g₀ a) : ℝ) - succProbability (g₁ a))| ≤
      succProbability (e a)) :
    advantage (μ.bind f₀) (μ.bind f₁) ≤
      succProbability (μ.bind e) + advantage (μ.bind g₀) (μ.bind g₁) := by
  have hSide (u₀ u₁ v₀ v₁ : α → Game) (hu : ∀ a ∈ μ.support,
      (succProbability (u₀ a) : ℝ) + succProbability (v₁ a) ≤
        succProbability (u₁ a) + succProbability (v₀ a) + succProbability (e a)) :
      (succProbability (μ.bind u₀) : ℝ) + succProbability (μ.bind v₁) ≤
        succProbability (μ.bind u₁) + succProbability (μ.bind v₀) +
          succProbability (μ.bind e) := by
    simp only [← NNReal.coe_add, NNReal.coe_le_coe, ← ENNReal.coe_le_coe, ENNReal.coe_add,
      coe_succProbability_ennreal, PMF.bind_apply, ← tsum_add] at hu ⊢
    exact tsum_le_tsum fun a => if ha : μ a = 0 then by simp [ha] else by
      simpa only [mul_add] using mul_le_mul' le_rfl (hu a ((PMF.mem_support_iff μ a).mpr ha))
  have h1 := hSide f₀ f₁ g₀ g₁ fun a ha => by linarith [(abs_le.mp (hpt a ha)).2]
  have h2 := hSide f₁ f₀ g₁ g₀ fun a ha => by linarith [(abs_le.mp (hpt a ha)).1]
  rw [← NNReal.coe_le_coe, NNReal.coe_add, coe_advantage, coe_advantage, abs_le]
  exact ⟨by linarith [neg_le_abs ((succProbability (μ.bind g₀) : ℝ) - succProbability (μ.bind g₁))],
    by linarith [le_abs_self ((succProbability (μ.bind g₀) : ℝ) - succProbability (μ.bind g₁))]⟩

end Cslib.Crypto.Game
